-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:04:46.529875+00:00
-- url     : https://prove2.me/submissions/fab98f8a-9d5a-4dd7-a675-f4c7d671793a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
import Theorems.hex_3d.hex_15.Thm_CarbonPricingTraffic_minimal_price_rational
import Theorems.hex_50.hex_ad.Thm_CarbonPricingTraffic_theorem_5_2_algorithm

open CarbonPricingTraffic in
theorem solution :
    ∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∃ q : ℚ, alg (D.encodeWithBudget B) = encRat q ∧
          IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B}
            (q : ℝ) := by
  obtain ⟨alg, hpoly, halg⟩ := theorem_5_2_algorithm
  refine ⟨alg, hpoly, fun D B hD hB hfeas => ?_⟩
  obtain ⟨q, hq⟩ := minimal_price_rational D B hD hB hfeas
  exact ⟨q, halg D B hD hB hfeas q hq, hq⟩
