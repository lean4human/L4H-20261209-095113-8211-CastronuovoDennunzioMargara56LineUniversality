import Target
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-!
Affirmative answer to Castronuovo–Dennunzio–Margara Question 5.6, with `n = 4` and `k = 2`.

The rule is `φ(a, b, c, d) = ¬a ∧ ((b ∧ ¬c) ∨ d)` on the window at offsets `-1, 0, 1, 2`.

* Universal: the line seed repeats the word `x, y, 0, 0, 1` on the sites `-5, …, 14` and is
  zero elsewhere. All sixteen two-input letters occur on sites `0, …, 4` at times `0, …, 5`.
  This is checked by kernel evaluation of the orbit.
* Not strongly universal: inputs at odd offsets enter negatively and inputs at even offsets
  enter positively, so the rule preserves the checkerboard order. If `x` occurs at exactly one
  site, changing `x` moves every orbit evaluation in one checkerboard direction. The XOR
  letter would have to move in both directions at its site, so it never occurs.

The argument is adapted from the TrureTuring declaration
`D5/S3/StatisticalMechanics/CellularAutomata/CastronuovoSeeds` at commit
2882afff00aba75d4fbf75339d3ca237942c4588 (Apache-2.0). It is restated here against the
target definitions; the periodic ring seed and the light-cone step are replaced by direct
evaluation on the line.
-/

/-- The Boolean form of the rule. -/
def cdmRule (a b c d : Bool) : Bool := !a && ((b && !c) || d)

/-- The rule of arity four. -/
def cdmPhi : CastronuovoLine.LocalRule 4 := fun w => cdmRule (w 0) (w 1) (w 2) (w 3)

/-- One step of the rule on a single Boolean configuration. -/
def cdmStep (P : ℤ → Bool) (i : ℤ) : Bool :=
  cdmPhi (fun j => P (i + CastronuovoLine.offset j))

/-- Evaluation of a configuration of letters at one input. -/
def cdmEval {k : ℕ} (P : CastronuovoLine.Configuration k) (u : CastronuovoLine.Inputs k) :
    ℤ → Bool :=
  fun i => P i u

private theorem cdm_step_eq (P : ℤ → Bool) (i : ℤ) :
    cdmStep P i = cdmRule (P (i - 1)) (P i) (P (i + 1)) (P (i + 2)) := by
  change cdmRule (P (i + (-1))) (P (i + 0)) (P (i + 1)) (P (i + 2)) = _
  rw [add_zero, sub_eq_add_neg]

private theorem cdm_eval_orbit (t : ℕ) (P : CastronuovoLine.Configuration 2)
    (u : CastronuovoLine.Inputs 2) :
    cdmEval (CastronuovoLine.orbit (CastronuovoLine.lineStep cdmPhi) t P) u =
      CastronuovoLine.orbit cdmStep t (cdmEval P u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change cdmStep (cdmEval (CastronuovoLine.orbit (CastronuovoLine.lineStep cdmPhi) t P) u) = _
    rw [ih]
    rfl

/-! The universal seed. -/

/-- The repeated word `x, y, 0, 0, 1`, indexed by the residue modulo five. -/
def cdmWord (r : ℤ) : CastronuovoLine.Letter 2 :=
  if r = 0 then CastronuovoLine.projection 0
  else if r = 1 then CastronuovoLine.projection 1
  else if r = 4 then CastronuovoLine.constantLetter true
  else CastronuovoLine.constantLetter false

/-- Four copies of the word on the sites `-5, …, 14`, and zero elsewhere. -/
def cdmSeed : CastronuovoLine.Configuration 2 := fun i =>
  if -5 ≤ i ∧ i ≤ 14 then cdmWord (i % 5) else CastronuovoLine.constantLetter false

private theorem cdm_seed_is_line_seed : CastronuovoLine.LineSeed cdmSeed := by
  refine ⟨?_, false, ?_⟩
  · intro i
    simp only [cdmSeed, cdmWord]
    split_ifs <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr ⟨0, rfl⟩)
      | exact Or.inr (Or.inr ⟨1, rfl⟩)
  · refine (Set.finite_Icc (-5 : ℤ) 14).subset ?_
    intro i hi
    have hi' : cdmSeed i ≠ CastronuovoLine.constantLetter false := hi
    by_contra h
    have outside : ¬ (-5 ≤ i ∧ i ≤ 14) := by simpa only [Set.mem_Icc] using h
    exact hi' (ite_eq_right outside)

/-- Two-input assignments. -/
def cdmAssign (x y : Bool) : CastronuovoLine.Inputs 2 := ![x, y]

private theorem cdm_assign_surjective (u : CastronuovoLine.Inputs 2) :
    ∃ x y, u = cdmAssign x y := by
  refine ⟨u 0, u 1, ?_⟩
  funext j
  fin_cases j <;> rfl

/-- The letter whose truth table is the four low bits of `m`. -/
def cdmDecode (m : ℕ) : CastronuovoLine.Letter 2 :=
  fun u => m.testBit (2 * (u 0).toNat + (u 1).toNat)

/-- The number below sixteen with the four given bits. -/
def cdmMaskOf (b00 b01 b10 b11 : Bool) : Fin 16 :=
  ⟨b00.toNat + 2 * b01.toNat + 4 * b10.toNat + 8 * b11.toNat, by
    cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> decide⟩

/-- The truth table of a letter as a number below sixteen. -/
def cdmEncode (f : CastronuovoLine.Letter 2) : Fin 16 :=
  cdmMaskOf (f (cdmAssign false false)) (f (cdmAssign false true))
    (f (cdmAssign true false)) (f (cdmAssign true true))

private theorem cdm_decode_encode (f : CastronuovoLine.Letter 2) :
    cdmDecode (cdmEncode f).val = f := by
  funext u
  obtain ⟨x, y, rfl⟩ := cdm_assign_surjective u
  unfold cdmEncode
  cases x <;> cases y <;>
    cases f (cdmAssign false false) <;>
    cases f (cdmAssign false true) <;>
    cases f (cdmAssign true false) <;>
    cases f (cdmAssign true true) <;>
    rfl

/-- The time at which the letter with table `m` occurs. -/
def cdmTime (m : Fin 16) : ℕ :=
  ![0, 3, 1, 2, 2, 1, 4, 5, 3, 2, 0, 1, 0, 4, 2, 0] m

/-- The site at which the letter with table `m` occurs. -/
def cdmSite (m : Fin 16) : ℤ :=
  ![2, 2, 1, 4, 0, 2, 1, 4, 0, 2, 1, 4, 0, 2, 1, 4] m

private theorem cdm_table : ∀ m : Fin 16, ∀ x y : Bool,
    CastronuovoLine.orbit (CastronuovoLine.lineStep cdmPhi) (cdmTime m) cdmSeed (cdmSite m)
        (cdmAssign x y) = cdmDecode m.val (cdmAssign x y) := by
  decide +kernel

private theorem cdm_universal : CastronuovoLine.Universal cdmPhi 2 := by
  refine ⟨cdmSeed, cdm_seed_is_line_seed, Set.eq_univ_iff_forall.2 ?_⟩
  intro f
  rw [Set.mem_ofPred_eq]
  refine ⟨cdmSite (cdmEncode f), cdmTime (cdmEncode f), ?_⟩
  refine Eq.trans ?_ (cdm_decode_encode f)
  funext u
  obtain ⟨x, y, rfl⟩ := cdm_assign_surjective u
  exact cdm_table (cdmEncode f) x y

/-! Simple line seeds are incomplete. -/

/-- The checkerboard order: `≤` at even sites and `≥` at odd sites. -/
def cdmCheckerLE (P Q : ℤ → Bool) : Prop :=
  ∀ i, if i % 2 = 0 then P i ≤ Q i else Q i ≤ P i

private theorem cdm_step_checker_mono {P Q : ℤ → Bool} (h : cdmCheckerLE P Q) :
    cdmCheckerLE (cdmStep P) (cdmStep Q) := by
  have mono (a a' b b' c c' d d' : Bool) :
      a' ≤ a → b ≤ b' → c' ≤ c → d ≤ d' → cdmRule a b c d ≤ cdmRule a' b' c' d' := by
    cases a <;> cases a' <;> cases b <;> cases b' <;>
      cases c <;> cases c' <;> cases d <;> cases d' <;> decide
  intro i
  by_cases even : i % 2 = 0
  · simp only [ite_eq_left even, cdm_step_eq]
    apply mono
    · simpa only [ite_eq_right (show (i - 1) % 2 ≠ 0 by omega)] using h (i - 1)
    · simpa only [ite_eq_left even] using h i
    · simpa only [ite_eq_right (show (i + 1) % 2 ≠ 0 by omega)] using h (i + 1)
    · simpa only [ite_eq_left (show (i + 2) % 2 = 0 by omega)] using h (i + 2)
  · simp only [ite_eq_right even, cdm_step_eq]
    apply mono
    · simpa only [ite_eq_left (show (i - 1) % 2 = 0 by omega)] using h (i - 1)
    · simpa only [ite_eq_right even] using h i
    · simpa only [ite_eq_left (show (i + 1) % 2 = 0 by omega)] using h (i + 1)
    · simpa only [ite_eq_right (show (i + 2) % 2 ≠ 0 by omega)] using h (i + 2)

private theorem cdm_orbit_checker_mono {P Q : ℤ → Bool} (h : cdmCheckerLE P Q) (t : ℕ) :
    cdmCheckerLE (CastronuovoLine.orbit cdmStep t P) (CastronuovoLine.orbit cdmStep t Q) := by
  induction t with
  | zero => exact h
  | succ t ih => exact cdm_step_checker_mono ih

private theorem cdm_eval_checker_mono (P : CastronuovoLine.Configuration 2)
    (u v : CastronuovoLine.Inputs 2) (t : ℕ) (h : cdmCheckerLE (cdmEval P u) (cdmEval P v)) :
    cdmCheckerLE (cdmEval (CastronuovoLine.orbit (CastronuovoLine.lineStep cdmPhi) t P) u)
      (cdmEval (CastronuovoLine.orbit (CastronuovoLine.lineStep cdmPhi) t P) v) := by
  rw [cdm_eval_orbit, cdm_eval_orbit]
  exact cdm_orbit_checker_mono h t

private theorem cdm_checker_of_single_site {P Q : ℤ → Bool} (x : ℤ)
    (agree : ∀ i, i ≠ x → P i = Q i)
    (atSite : if x % 2 = 0 then P x ≤ Q x else Q x ≤ P x) : cdmCheckerLE P Q := by
  intro i
  by_cases hi : i = x
  · simpa only [hi] using atSite
  · rw [agree i hi]
    split <;> exact Bool.le_refl _

private theorem cdm_simple_initial_order {P : CastronuovoLine.Configuration 2}
    (alphabet : ∀ i, CastronuovoLine.InSeedAlphabet (P i)) (simple : CastronuovoLine.Simple P) :
    (∀ y, cdmCheckerLE (cdmEval P (cdmAssign false y)) (cdmEval P (cdmAssign true y))) ∨
    (∀ y, cdmCheckerLE (cdmEval P (cdmAssign true y)) (cdmEval P (cdmAssign false y))) := by
  obtain ⟨x, atX, uniqueX⟩ := simple 0
  have agree (i : ℤ) (hi : i ≠ x) (y : Bool) :
      cdmEval P (cdmAssign false y) i = cdmEval P (cdmAssign true y) i := by
    change P i (cdmAssign false y) = P i (cdmAssign true y)
    rcases alphabet i with h | h | ⟨j, h⟩
    · rw [h]
      rfl
    · rw [h]
      rfl
    · fin_cases j
      · exact (hi (uniqueX i h)).elim
      · rw [h]
        rfl
  by_cases even : x % 2 = 0
  · left
    intro y
    apply cdm_checker_of_single_site x (fun i hi => agree i hi y)
    simp only [ite_eq_left even, cdmEval, atX]
    exact (by decide : false ≤ true)
  · right
    intro y
    apply cdm_checker_of_single_site x (fun i hi => (agree i hi y).symm)
    simp only [ite_eq_right even, cdmEval, atX]
    exact (by decide : false ≤ true)

/-- The XOR letter. -/
def cdmXor : CastronuovoLine.Letter 2 := fun u => Bool.xor (u 0) (u 1)

private theorem cdm_simple_omits_xor {P : CastronuovoLine.Configuration 2}
    (alphabet : ∀ i, CastronuovoLine.InSeedAlphabet (P i)) (simple : CastronuovoLine.Simple P)
    (i : ℤ) (t : ℕ) :
    CastronuovoLine.orbit (CastronuovoLine.lineStep cdmPhi) t P i ≠ cdmXor := by
  intro realized
  rcases cdm_simple_initial_order alphabet simple with h | h <;>
    by_cases even : i % 2 = 0
  · have bad := cdm_eval_checker_mono P _ _ t (h true) i
    simp only [ite_eq_left even, cdmEval, realized] at bad
    exact (by decide : ¬ true ≤ false) bad
  · have bad := cdm_eval_checker_mono P _ _ t (h false) i
    simp only [ite_eq_right even, cdmEval, realized] at bad
    exact (by decide : ¬ true ≤ false) bad
  · have bad := cdm_eval_checker_mono P _ _ t (h false) i
    simp only [ite_eq_left even, cdmEval, realized] at bad
    exact (by decide : ¬ true ≤ false) bad
  · have bad := cdm_eval_checker_mono P _ _ t (h true) i
    simp only [ite_eq_right even, cdmEval, realized] at bad
    exact (by decide : ¬ true ≤ false) bad

private theorem cdm_not_strongly_universal : ¬ CastronuovoLine.StronglyUniversal cdmPhi 2 := by
  rintro ⟨P, ⟨alphabet, _⟩, simple, complete⟩
  have hx : ∃ i : ℤ, ∃ t : ℕ,
      CastronuovoLine.orbit (CastronuovoLine.lineStep cdmPhi) t P i = cdmXor :=
    Set.eq_univ_iff_forall.1 complete cdmXor
  obtain ⟨i, t, h⟩ := hx
  exact cdm_simple_omits_xor alphabet simple i t h

theorem wishpool_solution : wishpool_target_prop :=
  ⟨4, cdmPhi, 2, by decide, by decide, cdm_universal, cdm_not_strongly_universal⟩
