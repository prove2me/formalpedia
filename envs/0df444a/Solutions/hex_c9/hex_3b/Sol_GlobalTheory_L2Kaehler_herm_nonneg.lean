-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.herm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:59:22.199853+00:00
-- url     : https://prove2.me/submissions/464bdc0e-4299-42fb-85bd-2c7600004ca7

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_c5.hex_b9.Thm_GlobalTheory_L2Kaehler_herm_eq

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
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) (ξ : Fin n → ℂ) :
    0 ≤ herm H ξ := by
  rw [herm_eq]; exact hH.posSemidef.re_dotProduct_nonneg _
end GlobalTheory.L2Kaehler
