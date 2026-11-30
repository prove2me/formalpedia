-- Prove2me | solution 1 for Scott1980.Neighborhood.toElementMap_sectionMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:50.770848+00:00
-- url     : https://prove2.me/submissions/1f8e97d5-44fa-46b4-89ce-5dac989c97f1

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Theorems.hex_4e.hex_6a.Thm_Scott1980_Neighborhood_fixedNbhd_mem
import Theorems.hex_2a.hex_52.Thm_Scott1980_Neighborhood_principal_le_of_mem
import Theorems.hex_0d.hex_00.Thm_Scott1980_Neighborhood_eq_iSupDirected_principal
import Theorems.hex_99.hex_99.Thm_Scott1980_Neighborhood_toElementMap_iSupDirected_fixed
import Theorems.hex_59.hex_4e.Thm_Scott1980_Neighborhood_toElementMap_sectionMap_principal
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_0b.hex_21.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_mem_iff_principal
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_4b.hex_55.Thm_Scott1980_Neighborhood_NeighborhoodSystem_iSupDirected_le
import Theorems.hex_73.hex_78.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_iSupDirected
import Theorems.hex_ed.hex_74.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iSupDirected
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
import Theorems.hex_6a.hex_99.Thm_Scott1980_Neighborhood_NeighborhoodSystem_principal_le_iff
import Theorems.hex_4e.hex_86.Thm_Scott1980_Neighborhood_isRetraction_idMap
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
attribute [local simp] Scott1980.Neighborhood.isRetraction_idMap


attribute [local simp] Scott1980.Neighborhood.fixedNbhd_mem
attribute [local simp] Scott1980.Neighborhood.toElementMap_sectionMap_principal

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}
variable {β : Type u} {F : NeighborhoodSystem β} (e : FixSet a ≃o F.Element)
namespace Scott1980.Neighborhood
theorem _root_.solution (w' : F.Element) :
    (sectionMap e).toElementMap w' = (e.symm w').1 := by
  have hdirC : ∀ i j : {X : Set β // w'.mem X}, ∃ k : {X : Set β // w'.mem X},
      (e.symm (F.principal (w'.sub i.2))).1 ≤ (e.symm (F.principal (w'.sub k.2))).1 ∧
        (e.symm (F.principal (w'.sub j.2))).1 ≤ (e.symm (F.principal (w'.sub k.2))).1 :=
    fun i j => ⟨⟨i.1 ∩ j.1, w'.inter_mem i.2 j.2⟩,
      e.symm.monotone ((F.principal_le_iff (w'.sub i.2) (w'.sub (w'.inter_mem i.2 j.2))).mpr
        Set.inter_subset_left),
      e.symm.monotone ((F.principal_le_iff (w'.sub j.2) (w'.sub (w'.inter_mem i.2 j.2))).mpr
        Set.inter_subset_right)⟩
  have hS_eq : (sectionMap e).toElementMap w' =
      iSupDirected (fun i : {X : Set β // w'.mem X} => (e.symm (F.principal (w'.sub i.2))).1)
        hdirC := by
    apply Element.ext
    intro Z
    rw [toElementMap_mem_iff_principal, mem_iSupDirected]
    constructor
    · rintro ⟨X, hX, hZ⟩; rw [toElementMap_sectionMap_principal] at hZ; exact ⟨⟨X, hX⟩, hZ⟩
    · rintro ⟨⟨X, hX⟩, hZ⟩; exact ⟨X, hX, by rwa [toElementMap_sectionMap_principal]⟩
  have hfixC : ∀ i : {X : Set β // w'.mem X},
      a.toElementMap (e.symm (F.principal (w'.sub i.2))).1 =
        (e.symm (F.principal (w'.sub i.2))).1 :=
    fun i => (e.symm (F.principal (w'.sub i.2))).2
  apply le_antisymm
  · rw [hS_eq]
    apply iSupDirected_le
    intro i
    exact e.symm.monotone (principal_le_of_mem i.2)
  · have hSfix : a.toElementMap ((sectionMap e).toElementMap w') =
        (sectionMap e).toElementMap w' := by
      rw [hS_eq]; exact toElementMap_iSupDirected_fixed _ hdirC hfixC
    have key : w' ≤ e ⟨(sectionMap e).toElementMap w', hSfix⟩ := by
      refine le_trans (le_of_eq (eq_iSupDirected_principal w'))
        (iSupDirected_le _ (principalFamily_directed w') ?_)
      intro i
      have : e.symm (F.principal (w'.sub i.2)) ≤ ⟨(sectionMap e).toElementMap w', hSfix⟩ := by
        show (e.symm (F.principal (w'.sub i.2))).1 ≤ (sectionMap e).toElementMap w'
        rw [hS_eq]
        exact le_iSupDirected _ hdirC i
      have := e.monotone this
      rwa [e.apply_symm_apply] at this
    have := e.symm.monotone key
    rwa [e.symm_apply_apply] at this
end Scott1980.Neighborhood
