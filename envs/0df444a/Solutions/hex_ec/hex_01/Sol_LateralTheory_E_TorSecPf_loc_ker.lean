-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.loc_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:03.828048+00:00
-- url     : https://prove2.me/submissions/9b05b7ef-f734-4e24-8bd1-ac9c6ddf9f28

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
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
variable {S : Type} [CommRing S] (u v : S) {w : S}
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (hw : u * v = w) (ρ : Localization.Away u →+* Localization.Away w)
    (hρ : ∀ a, ρ (algebraMap S _ a) = algebraMap S _ a) (y : Localization.Away u) (hy : ρ y = 0) :
    ∃ n : ℕ, algebraMap S _ v ^ n * y = 0 := by
  subst hw
  obtain ⟨m, a, h⟩ := IsLocalization.Away.surj u y
  have : algebraMap S (Localization.Away (u * v)) a = 0 := by
    rw [← hρ, ← h, map_mul, hy, zero_mul]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (u * v)) _ a).1 this
  refine ⟨n, ?_⟩
  have hunit : IsUnit (algebraMap S (Localization.Away u) u ^ (n + m)) :=
    (IsLocalization.Away.algebraMap_isUnit u).pow _
  apply hunit.mul_left_cancel
  rw [mul_zero]
  calc algebraMap S (Localization.Away u) u ^ (n + m) * (algebraMap S _ v ^ n * y)
      = algebraMap S _ ((u * v) ^ n * a) := by rw [map_mul (algebraMap _ _) ((u * v) ^ n) a, ← h, map_pow, map_mul]; ring
    _ = 0 := by simp only at hn; rw [hn, map_zero]
end LateralTheory.E.TorSecPf
