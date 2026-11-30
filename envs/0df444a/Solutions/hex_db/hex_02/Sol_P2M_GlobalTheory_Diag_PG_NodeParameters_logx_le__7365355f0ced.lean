-- Prove2me | solution 1 for P2M_GlobalTheory_Diag_PG_NodeParameters_logx_le__7365355f0ced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:38:44.705551+00:00
-- url     : https://prove2.me/submissions/f47ca57e-72ff-400c-ab6d-3c34717ad992

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NodesOfSizeData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Diag.PG
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.NodeParameters
namespace GlobalTheory.Diag.PG.NodeParameters
theorem _root_.solution {eps x : ℝ} (he : 0 < eps) (hx : 0 ≤ x) : Real.log x ≤ 3 * x ^ (eps / 3) / eps := by
  have := Real.log_le_rpow_div hx (by positivity : 0 < eps / 3)
  calc _ ≤ _ := this
    _ = _ := by field_simp
end GlobalTheory.Diag.PG.NodeParameters
