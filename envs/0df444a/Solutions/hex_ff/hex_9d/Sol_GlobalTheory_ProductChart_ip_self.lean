-- Prove2me | solution 1 for GlobalTheory.ProductChart.ip_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:52:01.917839+00:00
-- url     : https://prove2.me/submissions/bf5747b6-dc34-4c4c-b728-66a59cedea73

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Theorems.hex_f4.hex_dc.Thm_GlobalTheory_ProductChart_ip_apply
import Theorems.hex_b8.hex_f1.Thm_GlobalTheory_NearUnitaryExp_hs_eq_re_trace
import Theorems.hex_ea.hex_72.Thm_GlobalTheory_NearUnitaryExp_norm_sq_eq_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open scoped Matrix.Norms.Frobenius
open GlobalTheory.NearUnitaryExp
variable {n : ℕ}
namespace GlobalTheory.ProductChart
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) : ip X X = ‖X‖ ^ 2 := by
  rw [norm_sq_eq_hs, hs_eq_re_trace, ip_apply, Matrix.trace_mul_comm]
end GlobalTheory.ProductChart
