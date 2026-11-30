-- Prove2me | solution 1 for GroundTheory.GroupCoh.isZero_tateCohomology_of_nsmul_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T05:29:07.963908+00:00
-- url     : https://prove2.me/submissions/6f310294-46cf-4a60-8e27-cdbf897acced

import Mathlib
import Definitions.hex_4e.hex_24.Def_GroundTheory_TateCohomology_PGroupCohTrivialInt
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
import Theorems.hex_46.hex_bb.Thm_GroundTheory_GroupCoh_card_smul_tateCohomology
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
namespace GroundTheory.GroupCoh
theorem _root_.solution {H : Type} [Group H] [Fintype H]
    (hH : IsPGroup p H) (A : Rep ℤ H) (n : ℤ)
    (hinj : Function.Injective fun x : tateCohomology A n => p • x) :
    IsZero (tateCohomology A n) := by
  obtain ⟨m, hm⟩ := hH.exists_card_eq
  have hcard : Fintype.card H = p ^ m := by rw [← Nat.card_eq_fintype_card, hm]
  have key : ∀ (j : ℕ) (x : tateCohomology A n), p ^ j • x = 0 → x = 0 := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      apply ih
      apply hinj
      change p • (p ^ j • x) = p • 0
      rw [smul_zero, ← mul_smul, ← pow_succ']
      exact hx
  have : Subsingleton (tateCohomology A n) :=
    ⟨fun x y => by
      rw [key m x (hcard ▸ card_smul_tateCohomology A n x),
        key m y (hcard ▸ card_smul_tateCohomology A n y)]⟩
  exact ModuleCat.isZero_of_subsingleton _
end GroundTheory.GroupCoh
