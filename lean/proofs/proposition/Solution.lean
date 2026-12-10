-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.StatisticalMechanics.CellularAutomata.CastronuovoSeeds

open D5.S3.StatisticalMechanics.CellularAutomata

private theorem lineSeed_iff {k : ℕ} (P : CastronuovoLine.Configuration k) :
    CastronuovoLine.LineSeed P ↔ CastronuovoSeeds.LineSeed P := by
  simp only [CastronuovoLine.LineSeed, CastronuovoSeeds.LineSeed,
    CastronuovoSeeds.SeedAlphabet, CastronuovoSeeds.FiniteBackground,
    CastronuovoLine.InSeedAlphabet, CastronuovoSeeds.InSeedAlphabet,
    CastronuovoLine.constantLetter, CastronuovoSeeds.constant,
    CastronuovoLine.projection, CastronuovoSeeds.projection]

private theorem lineSimple_iff {k : ℕ} (P : CastronuovoLine.Configuration k) :
    CastronuovoLine.Simple P ↔ CastronuovoSeeds.Simple P := by
  simp only [CastronuovoLine.Simple, CastronuovoSeeds.Simple,
    CastronuovoLine.projection, CastronuovoSeeds.projection]

private theorem lineStep_eq {n k : ℕ} (φ : CastronuovoLine.LocalRule n) :
    CastronuovoLine.lineStep (k := k) φ = CastronuovoSeeds.lineStep (k := k) φ := by
  rfl

private theorem lineOrbit_eq {C : Type} (F : C → C) (t : ℕ) (P : C) :
    CastronuovoLine.orbit F t P = CastronuovoSeeds.orbit F t P := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simpa only [CastronuovoLine.orbit, CastronuovoSeeds.orbit] using congrArg F ih

private theorem lineComplete_iff {n k : ℕ} (φ : CastronuovoLine.LocalRule n)
    (P : CastronuovoLine.Configuration k) :
    CastronuovoLine.Complete (CastronuovoLine.lineStep φ) P ↔
      CastronuovoSeeds.Complete (CastronuovoSeeds.lineStep φ) P := by
  simp only [CastronuovoLine.Complete, CastronuovoSeeds.Complete,
    CastronuovoSeeds.Realized, lineStep_eq, lineOrbit_eq]

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨n, φ, k, hn, hk, hUniversal, hNotStrong⟩ := CastronuovoSeeds.question_5_6
  unfold wishpool_target_prop
  refine ⟨n, φ, k, hn, hk, ?_, ?_⟩
  · unfold CastronuovoSeeds.Universal at hUniversal
    unfold CastronuovoLine.Universal
    obtain ⟨P, hSeed, hComplete⟩ := hUniversal
    exact ⟨P, (lineSeed_iff P).mpr hSeed, (lineComplete_iff φ P).mpr hComplete⟩
  · intro hStrong
    unfold CastronuovoLine.StronglyUniversal at hStrong
    obtain ⟨P, hSeed, hSimple, hComplete⟩ := hStrong
    apply hNotStrong
    unfold CastronuovoSeeds.StronglyUniversal
    exact ⟨P, (lineSeed_iff P).mp hSeed, (lineSimple_iff P).mp hSimple,
      (lineComplete_iff φ P).mp hComplete⟩
