-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.act_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:13:32.111773+00:00
-- url     : https://prove2.me/submissions/bbeb6211-d8a7-4375-b938-51eff607878b

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
import Theorems.hex_c0.hex_b3.Thm_LateralTheory_E_LeafActSheafPf_sec_smul0
import Theorems.hex_f5.hex_18.Thm_LateralTheory_E_LeafActSheafPf_aug_smul0
import Theorems.hex_0f.hex_82.Thm_LateralTheory_E_LeafActSheafPf_good_unique
import Theorems.hex_12.hex_8e.Thm_LateralTheory_E_LeafActSheafPf_act_good
import Theorems.hex_17.hex_e7.Thm_LateralTheory_E_LeafUnitActPfAug_etale_tate_twist_zero_section_locally_lifts_to_ring_value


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
theorem _root_.solution (F : Shv (ZMod q)) {U : Scheme.{0}} (c : ULift.{1} (ZMod q)) (a : Sec (tw q 0) U) (b : Sec F U) :
    act F (c • a) b = c • act F a b := by
  refine good_unique F _ b _ _ (act_good F _ b) (good_of_loc F _ b _ ?_)
  obtain ⟨S, hS, hP⟩ := etale_tate_twist_zero_section_locally_lifts_to_ring_value q a
  refine ⟨S, hS, fun V g hg => ?_⟩
  obtain ⟨x, h⟩ := hP V g hg
  refine ⟨c • x, by rw [res_smul, h]; exact (sec_smul0 c x).symm, ?_⟩
  rw [res_smul, act_good F a b V g x h, aug_smul0, smul_eq_mul, mul_smul]
end LateralTheory.E.LeafActSheafPf
