-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.herm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:30:16.802192+00:00
-- url     : https://prove2.me/submissions/ce8448e9-1f59-4b92-a7d0-37985de2f2d7

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
namespace GlobalTheory.L2Kaehler
theorem _root_.solution (H : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n → ℂ) :
    herm H ξ = (star (star ξ) ⬝ᵥ H *ᵥ star ξ).re := by
  simp only [herm, star_star, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    RCLike.star_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [Complex.conj_conj]; ring
end GlobalTheory.L2Kaehler
