-- Prove2me | solution 1 for DirectedVanKampen.PushoutFunctor.functor_uniq_aux_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:58:55.708785+00:00
-- url     : https://prove2.me/submissions/d69c88d4-d983-4b9b-8b7c-a90724e747e9

import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_2e.hex_0f.Def_Lean4_dihomotopy_cover
import Definitions.hex_b9.hex_73.Def_Lean4_pushout_alternative
import Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
import Definitions.hex_dc.hex_f6.Def_Lean4_morphism_aux
import Definitions.hex_0c.hex_75.Def_Lean4_path_descent_helpers
import Theorems.hex_4e.hex_d7.Thm_DirectedVanKampen_PushoutFunctor_functor_uniq_of_covered
import Theorems.hex_a8.hex_84.Thm_Dipath_Dihomotopic_comp_lift
import Theorems.hex_2e.hex_c1.Thm_Dipath_Dihomotopic_quot_reparam
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_b2.hex_f9.Thm_Fraction_lt_one_of_lt
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_af.hex_46.Thm_Fraction_pos_of_pos
import Theorems.hex_30.hex_d4.Thm_FundamentalCategory_comp_eq
import Theorems.hex_5e.hex_fd.Thm_P2M_SplitProperties_AuxEqualities_h__a0146e1123b1
import Theorems.hex_f8.hex_3b.Thm_P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
import Theorems.hex_84.hex_69.Thm_SplitDipath_first_trans_second_reparam_eq_self
import Theorems.hex_5e.hex_15.Thm_SplitPath_first_trans_second_reparam_eq_self
import Theorems.hex_6e.hex_5a.Thm_unitIAux_zero_le
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped unitInterval Classical FundamentalCategory
attribute [local instance] Dipath.Dihomotopic.setoid
noncomputable section
open DirectedVanKampen
open FundamentalCategory DiSubtype CategoryTheory
variable {X : dTopCat.{u}} {X₁ X₂ : Set X}
variable (hX : X₁ ∪ X₂ = Set.univ)
variable (X₁_open : IsOpen X₁) (X₂_open : IsOpen X₂)
local notation "i₁" => dTopCat.DirectedSubsetHom $ Set.inter_subset_left
local notation "i₂" => dTopCat.DirectedSubsetHom $ Set.inter_subset_right
local notation "j₁" => dTopCat.DirectedSubtypeHom X₁
local notation "j₂" => dTopCat.DirectedSubtypeHom X₂
open DirectedVanKampen.PushoutFunctor
open Dipath Dipath.covered Dipath.covered_partwise
variable {x y : X} {C : CategoryTheory.Cat.{u, u}}
variable (F₁ : (dπₓ (dTopCat.of X₁) ⟶ C)) (F₂ : (dπₓ (dTopCat.of X₂) ⟶ C))
variable (h_comm : (dπₘ (dTopCat.DirectedSubsetHom $ Set.inter_subset_left)) ≫ F₁ =
                  ((dπₘ (dTopCat.DirectedSubsetHom $ Set.inter_subset_right)) ≫ F₂))
local notation "F_obj" => FunctorOnObj hX F₁ F₂
variable {F₁ F₂}
local notation "F₀" => FunctorOnHomOfCovered hX h_comm
local notation "Fₙ" => FunctorOnHomOfCoveredPartwise hX h_comm
local notation "Fh_aux" => FunctorOnHomAux hX X₁_open X₂_open h_comm
local notation "F_hom" => FunctorOnHom hX X₁_open X₂_open h_comm
local notation "F" => Functor hX X₁_open X₂_open h_comm
namespace DirectedVanKampen.PushoutFunctor
theorem _root_.solution (F' : (dπₓ X) ⟶ C) (h₁ : (dπₘ j₁) ≫ F' = F₁) (h₂ : (dπₘ j₂) ≫ F' = F₂) {n : ℕ} :
    Π {x y : X} {γ : Dipath x y} (_ : covered_partwise hX γ n), F'.toFunctor.map ⟦γ⟧ =
      (eqToHom (functor_uniq_aux_obj hX X₁_open X₂_open h_comm F' h₁ h₂ x)) ≫ (F).toFunctor.map ⟦γ⟧
        ≫ (eqToHom (functor_uniq_aux_obj hX X₁_open X₂_open h_comm F' h₁ h₂ y).symm) := by
  induction n
  case zero =>
    intros x y γ hγ
    exact functor_uniq_of_covered _ _ _ _ F' h₁ h₂ hγ
  case succ n ih =>
    intros x y γ hγ
    let T := Fraction (Nat.succ_pos n.succ) (Nat.succ_le_succ (Nat.zero_le n.succ)) -- T = 1/(n+1+1)
    have hT₀ : 0 < T := Fraction.pos_of_pos (zero_lt_one) _
    have hT₁ : T < 1 := Fraction.lt_one_of_lt (zero_le_one) (Nat.succ_lt_succ (Nat.succ_pos n))
    rw [SplitDipath.first_trans_second_reparam_eq_self γ hT₀ hT₁]
    rw [Dipath.Dihomotopic.quot_reparam]
    rw [Dipath.Dihomotopic.comp_lift]
    rw [← comp_eq]
    have hT : T = Fraction.ofPos (Nat.succ_pos n.succ) := by
      apply Subtype.ext
      simp [T, Fraction.Fraction_coe, Fraction.ofPos_coe]
    rw [CategoryTheory.Functor.map_comp]
    rw [CategoryTheory.Functor.map_comp]
    rw [functor_uniq_of_covered hX X₁_open X₂_open h_comm  F' h₁ h₂ hγ.left]
    rw [ih hγ.right]
    cases hT
    simp [T, Category.assoc]
end DirectedVanKampen.PushoutFunctor
