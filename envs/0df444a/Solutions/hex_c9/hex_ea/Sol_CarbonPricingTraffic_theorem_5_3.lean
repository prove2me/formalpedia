-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:56:04.171681+00:00
-- url     : https://prove2.me/submissions/3d44b90a-2fe0-49c9-8ace-9a10d2762d8a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_4a.hex_f2.Thm_CarbonPricingTraffic_market_price_interval_rational
import Theorems.hex_dc.hex_91.Thm_CarbonPricingTraffic_theorem_5_3_algorithm

open CarbonPricingTraffic in
theorem solution :
    (∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∃ (q : ℚ) (X : Fin D.nI × Fin D.nE → ℚ),
          alg (D.encodeWithBudget B) = encRat q ++ encEdgeFlow X ∧
          ∃ x : D.toPANetwork.PFlow,
            (D.toPANetwork.toInst hD).IsMarketEquilibrium D.toPANetwork.tau
              D.toPANetwork.pathExt B x q ∧
            D.toPANetwork.ceFlow x = fun ie => (X ie : ℝ)) ∧
    (∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∃ (lo : ℚ) (hi : Option ℚ),
          alg (D.encodeWithBudget B) = encInterval lo hi ∧
          {s : ℝ | (D.toPANetwork.toInst hD).IsMarketEqPrice D.toPANetwork.tau
              D.toPANetwork.pathExt B s} =
            (match hi with
              | none => Set.Ici (lo : ℝ)
              | some h => Set.Icc (lo : ℝ) (h : ℝ))) := by
  obtain ⟨h1, alg, hpoly, halg⟩ := theorem_5_3_algorithm
  refine ⟨h1, alg, hpoly, fun D B hD hB hfeas => ?_⟩
  obtain ⟨lo, hi, hset⟩ := market_price_interval_rational D B hD hB hfeas
  exact ⟨lo, hi, halg D B hD hB hfeas lo hi hset, hset⟩
