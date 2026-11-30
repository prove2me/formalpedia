-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.ddl_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:41.140375+00:00
-- url     : https://prove2.me/submissions/6511ce97-7f53-4bf6-89de-1b8cbeb257dc

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_34.hex_4e.Thm_GlobalTheory_MomN_MahlerProd_contDiff_ddl
import Theorems.hex_8d.hex_a8.Thm_GlobalTheory_MomN_MahlerProd_dd_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution {κ : Type} (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) {L L' : List κ} (h : L.Perm L') :
    ddl v L f = ddl v L' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (dd (v a)) ih
  | swap a b L => exact dd_comm (v b) (v a) (contDiff_ddl v hf L)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
end GlobalTheory.MomN.MahlerProd
