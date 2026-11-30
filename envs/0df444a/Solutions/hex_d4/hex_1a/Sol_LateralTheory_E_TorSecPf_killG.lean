-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.killG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:02:37.152383+00:00
-- url     : https://prove2.me/submissions/ee296b51-d23b-4d74-8ee2-a21c2a0b8c6c

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_ec.hex_01.Thm_LateralTheory_E_TorSecPf_loc_ker
import Theorems.hex_b3.hex_31.Thm_LateralTheory_E_TorSecPf_mem_tor
import Theorems.hex_43.hex_27.Thm_LateralTheory_E_TorSecPf_rL_alg
import Theorems.hex_04.hex_fe.Thm_LateralTheory_E_TorSecPf_kill
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (s : Tor f g hε →+* S) (hs : ∀ a, s (torMap f g hε a) = a) (t : Tor f g hε)
    (h0 : (t : Amb f g q).2 = 0) : algebraMap S (Localization.Away g) (s t) = 0 := by
  have htor := (mem_tor hε _).1 t.2
  have hz : ∀ k, rL f g ((t : Amb f g q).1 k) = 0 := fun k => by rw [htor k, h0]; simp
  obtain ⟨N, hN⟩ := kill hε s hs t g (fun k => loc_ker f g rfl (rL f g) rL_alg _ (hz k))
    (fun k => ⟨0, by rw [h0]; simp⟩)
  have := congrArg (algebraMap S (Localization.Away g)) hN
  rw [map_mul, map_pow, map_zero] at this
  exact ((IsLocalization.Away.algebraMap_isUnit g).pow N).mul_right_eq_zero.1 this
end LateralTheory.E.TorSecPf
