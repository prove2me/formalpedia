-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.act_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:13:38.542258+00:00
-- url     : https://prove2.me/submissions/3e62aedb-bc9a-4ae1-ab37-b2727324c11c

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
import Theorems.hex_11.hex_2e.Thm_LateralTheory_E_LeafActSheafPf_res_add
import Theorems.hex_16.hex_41.Thm_LateralTheory_E_LeafActSheafPf_loc_and
import Theorems.hex_42.hex_f3.Thm_LateralTheory_E_LeafActSheafPf_etaleTwistZero_sheafifiedSection_of_ring_add
import Theorems.hex_9f.hex_c6.Thm_LateralTheory_E_LeafActSheafPf_etaleTwistZero_augmentation_map_add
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
theorem _root_.solution (F : Shv (ZMod q)) {U : Scheme.{0}} (a₁ a₂ : Sec (tw q 0) U) (b : Sec F U) :
    act F (a₁ + a₂) b = act F a₁ b + act F a₂ b := by
  refine good_unique F _ b _ _ (act_good F _ b) (good_of_loc F _ b _ ?_)
  obtain ⟨S, hS, hP⟩ := loc_and (etale_tate_twist_zero_section_locally_lifts_to_ring_value q a₁) (etale_tate_twist_zero_section_locally_lifts_to_ring_value q a₂)
  refine ⟨S, hS, fun V g hg => ?_⟩
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ := hP V g hg
  refine ⟨x₁ + x₂, by rw [res_add, h₁, h₂]; exact (etaleTwistZero_sheafifiedSection_of_ring_add x₁ x₂).symm, ?_⟩
  rw [res_add, act_good F a₁ b V g x₁ h₁, act_good F a₂ b V g x₂ h₂, etaleTwistZero_augmentation_map_add, add_smul]
end LateralTheory.E.LeafActSheafPf
