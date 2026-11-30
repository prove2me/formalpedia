-- Prove2me | solution 1 for LateralTheory.E.ChainTower.El_of_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:11:58.961157+00:00
-- url     : https://prove2.me/submissions/63858bb6-65b4-4ae6-9554-4e5c1a8499f1

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
import Theorems.hex_09.hex_1f.Thm_LateralTheory_E_ChainTower_El_iso
import Theorems.hex_f7.hex_65.Thm_P2M_LateralTheory_E_ChainTower___top_1909ede9c266
import Theorems.hex_75.hex_41.Thm_LateralTheory_E_ChainTower_comp_ofHom_v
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
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace LateralTheory.E.ChainTower
theorem _root_.solution [HasZeroObject C] {X Y : C} (g : X ⟶ Y) (M : CochainComplex C ℤ) (k m n : ℤ) (hk : k + 1 = m)
    (hm : m + 1 = n) (h : Rl ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map g) M k m n) : El g M k m n := by
  refine El_iso (g := ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map g).f 0)
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).symm
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).symm
    (by simp [HomologicalComplex.single_map_f_self]) M k m n ?_
  intro α β hβ hα
  have hz : ∀ (Z : C) (p : ℤ), p ≠ 0 → IsZero (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Z).X p) :=
    fun Z p hp => HomologicalComplex.isZero_single_obj_X _ _ _ _ hp
  have hd : ∀ (Z : C), ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Z).d 0 (0 + 1) = 0 :=
    fun Z => (hz Z _ (by norm_num)).eq_of_tgt _ _
  obtain ⟨a, b, h1, h2⟩ := h (Cochain.single α m) (Cochain.single β n) (Cochain.ext _ _ (fun p q hpq => by
      by_cases hp : p = 0
      · subst hp
        obtain rfl : q = n + 1 := by omega
        rw [δ_top rfl _ 0 n _ (zero_add n) hpq (fun _ _ => Or.inr (hd Y)), Cochain.single_v, hβ]; rfl
      · exact (hz Y p hp).eq_of_src _ _)) (Cochain.ext _ _ (fun p q hpq => by
      by_cases hp : p = 0
      · subst hp
        obtain rfl : n = q := by omega
        rw [δ_top hm _ 0 m _ (zero_add m) hpq (fun _ _ => Or.inr (hd X)), Cochain.single_v, comp_ofHom_v,
          Cochain.single_v, hα]
      · exact (hz X p hp).eq_of_src _ _))
  refine ⟨a.v 0 k (zero_add k), b.v 0 m (zero_add m), ?_, ?_⟩
  · rw [← δ_top hm b 0 m n (zero_add m) (zero_add n) (fun _ _ => Or.inr (hd Y)), h1, Cochain.single_v]
  · rw [← δ_top hk a 0 k m (zero_add k) (zero_add m) (fun _ _ => Or.inr (hd X)), ← comp_ofHom_v, ← Cochain.add_v, h2,
      Cochain.single_v]
end LateralTheory.E.ChainTower
