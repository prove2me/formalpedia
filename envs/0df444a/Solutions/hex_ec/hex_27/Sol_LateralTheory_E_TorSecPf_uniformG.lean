-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.uniformG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:37.210106+00:00
-- url     : https://prove2.me/submissions/a11204c7-ce13-4ea8-86c8-7dc35bc4948f

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_7c.hex_8d.Thm_LateralTheory_E_TorSecPf_liftG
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
theorem _root_.solution : ∃ (N : ℕ) (t : ZMod q → Tor f g hε),
    ∀ k, (t k : Amb f g q).2 = Pi.single k (algebraMap S (Localization.Away g) g ^ N) := by
  classical
  choose n t ht using liftG hε (f := f) (g := g)
  have hle : ∀ m, n m ≤ ∑ m, n m := fun m => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
  refine ⟨∑ m, n m, fun k => torMap f g hε (g ^ (∑ m, n m - n k)) * t k, fun k => ?_⟩
  funext i
  show algebraMap S _ (g ^ (∑ m, n m - n k)) * (t k : Amb f g q).2 i = _
  rw [ht k]
  by_cases h : i = k
  · subst h; simp only [Pi.single_eq_same, map_pow]; rw [← pow_add, Nat.sub_add_cancel (hle i)]
  · simp [Pi.single_apply, h]
end LateralTheory.E.TorSecPf
