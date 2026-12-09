import Mathlib.Data.Set.Finite.Basic

abbrev CastronuovoLine.Inputs (k : ℕ) := Fin k → Bool
abbrev CastronuovoLine.Letter (k : ℕ) := CastronuovoLine.Inputs k → Bool
abbrev CastronuovoLine.LocalRule (n : ℕ) := (Fin n → Bool) → Bool
abbrev CastronuovoLine.Configuration (k : ℕ) := ℤ → CastronuovoLine.Letter k

def CastronuovoLine.constantLetter {k : ℕ} (b : Bool) : CastronuovoLine.Letter k :=
  fun _ => b

def CastronuovoLine.projection {k : ℕ} (j : Fin k) : CastronuovoLine.Letter k :=
  fun u => u j

/-- The neighborhood starts at offset `-⌊(n - 1)/2⌋`, in increasing site order. -/
def CastronuovoLine.offset {n : ℕ} (j : Fin n) : ℤ :=
  (j.val : ℤ) - ((n - 1) / 2 : ℕ)

/-- The lift applies the local rule pointwise to the letters in the neighborhood. -/
def CastronuovoLine.lineStep {n k : ℕ} (φ : CastronuovoLine.LocalRule n)
    (P : CastronuovoLine.Configuration k) : CastronuovoLine.Configuration k :=
  fun i u => φ (fun j => P (i + CastronuovoLine.offset j) u)

def CastronuovoLine.orbit {C : Type} (F : C → C) : ℕ → C → C
  | 0, P => P
  | t + 1, P => F (orbit F t P)

/-- The seed alphabet consists of the constants and the coordinate projections. -/
def CastronuovoLine.InSeedAlphabet {k : ℕ} (f : CastronuovoLine.Letter k) : Prop :=
  f = CastronuovoLine.constantLetter false ∨ f = CastronuovoLine.constantLetter true ∨
    ∃ j : Fin k, f = CastronuovoLine.projection j

def CastronuovoLine.LineSeed {k : ℕ} (P : CastronuovoLine.Configuration k) : Prop :=
  (∀ i, CastronuovoLine.InSeedAlphabet (P i)) ∧
    ∃ γ : Bool, {i | P i ≠ CastronuovoLine.constantLetter γ}.Finite

def CastronuovoLine.Simple {k : ℕ} (P : CastronuovoLine.Configuration k) : Prop :=
  ∀ j : Fin k, ∃! i : ℤ, P i = CastronuovoLine.projection j

/-- Every Boolean function of the inputs is a letter somewhere on the orbit. -/
def CastronuovoLine.Complete {k : ℕ}
    (F : CastronuovoLine.Configuration k → CastronuovoLine.Configuration k)
    (P : CastronuovoLine.Configuration k) : Prop :=
  {f | ∃ i : ℤ, ∃ t : ℕ, CastronuovoLine.orbit F t P i = f} = Set.univ

def CastronuovoLine.Universal {n : ℕ} (φ : CastronuovoLine.LocalRule n) (k : ℕ) : Prop :=
  ∃ P : CastronuovoLine.Configuration k,
    CastronuovoLine.LineSeed P ∧ CastronuovoLine.Complete (CastronuovoLine.lineStep φ) P

def CastronuovoLine.StronglyUniversal {n : ℕ} (φ : CastronuovoLine.LocalRule n) (k : ℕ) : Prop :=
  ∃ P : CastronuovoLine.Configuration k,
    CastronuovoLine.LineSeed P ∧ CastronuovoLine.Simple P ∧
      CastronuovoLine.Complete (CastronuovoLine.lineStep φ) P

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (φ : CastronuovoLine.LocalRule n) (k : ℕ),
    0 < n ∧ 0 < k ∧ CastronuovoLine.Universal φ k ∧ ¬ CastronuovoLine.StronglyUniversal φ k
