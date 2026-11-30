-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.ddl_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:21:41.741981+00:00
-- url     : https://prove2.me/submissions/1c8ca211-83a6-44b1-b8ba-91ea8681186a

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_34.hex_4e.Thm_GlobalTheory_MomN_MahlerProd_contDiff_ddl
import Theorems.hex_71.hex_ff.Thm_GlobalTheory_MomN_MahlerProd_dd_add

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
theorem _root_.solution {κ : Type} (v : κ → V) {F G : V → ℂ} (hF : ContDiff ℂ ∞ F) (hG : ContDiff ℂ ∞ G) :
    ∀ L : List κ, ddl v L (fun z => F z + G z) = fun z => ddl v L F z + ddl v L G z
  | [] => rfl
  | a :: L => by
    show dd (v a) (ddl v L _) = _
    rw [solution v hF hG L, dd_add _ (contDiff_ddl v hF L) (contDiff_ddl v hG L)]
    rfl
end GlobalTheory.MomN.MahlerProd
