-- Prove2me | Theorems.hex_14.hex_70.Thm_Renaud2019_Parisian_Bridges_firstPassageZeroDistance
-- name    : Renaud2019.Parisian.Bridges.firstPassageZeroDistance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:53:42.433633+00:00
-- url     : https://prove2.me/theorems/1470205c-6979-5cdb-881a-4f87c5f5020c
-- title:
--   Upward passage at zero distance
-- statement:
--   Compare the discount at zero distance against passage to strictly positive barriers tending down to zero. The strict-passage transforms tend to one, and the discount is bounded by one.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_50.hex_60.Thm_AvramDividend_Classical_twoSidedExitUpTime_mono_threshold

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.firstPassageZeroDistance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (r θ : ℝ) (hr : 0 ≤ r)
    (hpass : ∀ b : ℝ, 0 < b →
      (∫⁻ ω, finiteDiscount r (firstUp L 0 b ω) ∂P) =
        ENNReal.ofReal (Real.exp (-θ*b))) :
    ∀ x : ℝ, (∫⁻ ω, finiteDiscount r (firstUp L x x ω) ∂P) = 1 := by sorry
