-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.act_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:13:31.47169+00:00
-- url     : https://prove2.me/submissions/b2f15422-e8df-4ae6-9dc8-415c38788422

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
import Theorems.hex_0f.hex_82.Thm_LateralTheory_E_LeafActSheafPf_good_unique
import Theorems.hex_12.hex_8e.Thm_LateralTheory_E_LeafActSheafPf_act_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {q : ℕ}
namespace LateralTheory.E.LeafActSheafPf
theorem _root_.solution (F : Shv (ZMod q)) {V U : Scheme.{0}} (g : V ⟶ U) (a : Sec (tw q 0) U) (b : Sec F U) :
    Sec.res g (act F a b) = act F (Sec.res g a) (Sec.res g b) := by
  refine good_unique F _ _ _ _ (fun W k x hx => ?_) (act_good F _ _)
  rw [res_comp, res_comp]
  exact act_good F a b W (k ≫ g) x (by rw [← res_comp]; exact hx)
end LateralTheory.E.LeafActSheafPf
