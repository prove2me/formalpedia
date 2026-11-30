-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.B.dP_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T12:32:48.415865+00:00
-- url     : https://prove2.me/submissions/f0cdc2fa-4622-461f-81d8-1223b0bac4e9

import Definitions.hex_9a.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundB
import Definitions.hex_01.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBound
import Theorems.hex_dc.hex_40.Thm_PositivityTheory_Rg_Sw_WR_B_det_Bm_mul_det_Am


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.B
open PositivityTheory.Rg.Sw
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.WR.B
theorem _root_.solution {s : ℂ} (hs : s = 1 ∨ s = -1) (y : E n) : ((dP y : ℝ) : ℂ) = (Bm s y).det * (Am s y).det :=
  (det_Bm_mul_det_Am hs y).symm
end PositivityTheory.Rg.Sw.WR.B
