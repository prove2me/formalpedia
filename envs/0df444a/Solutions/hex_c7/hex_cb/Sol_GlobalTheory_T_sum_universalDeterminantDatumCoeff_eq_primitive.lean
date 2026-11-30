-- Prove2me | solution 1 for GlobalTheory.T.sum_universalDeterminantDatumCoeff_eq_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:21:36.603661+00:00
-- url     : https://prove2.me/submissions/e22030b7-4e4e-4b9e-89d1-c02940470124

import Mathlib
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitive
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_ff.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardSubspacesSupEqTop
import Definitions.hex_b1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitiveStatement
import Theorems.hex_aa.hex_50.Thm_GlobalTheory_ExportSeries_sum_univCoef_eq_prim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ExportSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k C : Type) [Field k] [Finite k] [AddCommGroup C] [Fintype C] (r n : ℕ), r ≤ n → ∀ (β : DetBases k r n) (κ : kˣ →* Multiplicative C) (y : Matrix (Fin r) (Fin n) k), ∑ c, univCoef β κ c y = prim y := by
  first | exact @GlobalTheory.ExportSeries.sum_univCoef_eq_prim | exact GlobalTheory.ExportSeries.sum_univCoef_eq_prim | (intros; apply GlobalTheory.ExportSeries.sum_univCoef_eq_prim <;> assumption)
end _root_.GlobalTheory.T
