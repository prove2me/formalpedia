-- Prove2me | solution 1 for irregularActualCreepingLadderHeightCriterionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:33:30.825152+00:00
-- url     : https://prove2.me/submissions/199bebc6-1251-442c-8d1e-9f9761c7ef47

import Theorems.hex_22.hex_c2.Thm_irregularAdmissibleMaximumClocksCannotCreepV1
import Theorems.hex_85.hex_ad.Thm_irregularAdmissibleClockAscendingHeightSlopeZeroV1
open MeasureTheory Filter Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hI : IsIrregularFor P X 0 (Ici 0))
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)) :
    ∀ x : ℝ, 0 < x →
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x ↔
        ∃ d : ℝ, 0 < d ∧ Tendsto (fun q : ℝ => (κ 0 (q : ℂ)).re / q) atTop (𝓝 d)) := by
  intro x hx
  rw [irregularAdmissibleMaximumClocksCannotCreepV1 P X F L hX hL hI x hx]
  have hz := irregularAdmissibleClockAscendingHeightSlopeZeroV1 P X F L κ hX hL hI hκ
  constructor
  · intro h
    exact (lt_irrefl _ h).elim
  · rintro ⟨d,hd,ht⟩
    have he : d = 0 := tendsto_nhds_unique ht hz
    exact (hd.ne' he).elim

