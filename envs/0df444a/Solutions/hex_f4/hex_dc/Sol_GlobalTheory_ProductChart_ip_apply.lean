-- Prove2me | solution 1 for GlobalTheory.ProductChart.ip_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:11:02.84062+00:00
-- url     : https://prove2.me/submissions/126ef16b-6b81-4ed3-90f7-3ef56590d94f

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset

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
theorem _root_.solution (X Y : Matrix (Fin n) (Fin n) ℂ) : ip X Y = ((X * Yᴴ).trace).re := rfl
end GlobalTheory.ProductChart
