-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.first_arrival_ruin_boundary
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:31:29.035585+00:00
-- url     : https://prove2.me/submissions/024c4fcf-7fe1-491d-8494-4574d7ac6bad

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (w : Ω) :
    (T 0 w : ℝ≥0∞) ≤ ruin L x T a w ↔
      (T 0 w : ℝ≥0∞) ≤ twoSidedExitDownTimeCorrected L (-x) w := by
  let t₀ := T 0 w
  have hp (s : ℝ≥0) (hs : s < t₀) : paid T a s w = 0 := by
    unfold paid
    have H (n : ℕ) : ¬ T n w ≤ s :=
      not_le_of_gt (hs.trans_le ((hT.2.2.1 w).2.1.monotone (Nat.zero_le n)))
    simp only [if_neg (H _),tsum_zero]
  have F (z : ℝ≥0 → ℝ) :
      ((t₀ : ℝ≥0∞) ≤ ⨅ (s : ℝ≥0) (_ : z s < 0), (s : ℝ≥0∞)) ↔
        ∀ s < t₀, 0 ≤ z s := by
    simp only [le_iInf_iff, ENNReal.coe_le_coe]
    constructor
    · intro h s hs
      exact le_of_not_gt (fun h' => (not_le_of_gt hs) (h s h'))
    · intro h s hs
      exact le_of_not_gt (fun h' => (not_lt_of_ge (h s h')) hs)
  have E : twoSidedExitDownTimeCorrected L (-x) w =
      ⨅ (s : ℝ≥0) (_ : x + L.X s w < 0), (s : ℝ≥0∞) := by
    unfold twoSidedExitDownTimeCorrected
    have H (s : ℝ≥0) : (L.X s w < -x) = (x + L.X s w < 0) := by
      apply propext
      constructor <;> intro H <;> linarith
    simp_rw [H]
  change ((t₀ : ℝ≥0∞) ≤ ⨅ (s : ℝ≥0) (_ : riskProcess L x (paid T a) s w < 0),
    (s : ℝ≥0∞)) ↔ _ ≤ twoSidedExitDownTimeCorrected L (-x) w
  rw [E,F,F]
  simp only [riskProcess]
  constructor <;> intro H s hs <;> simpa [hp s hs] using H s hs
