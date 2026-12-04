-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.BlowupSequenceData.append_isomorphic_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:55:39.069568+00:00
-- url     : https://prove2.me/submissions/fceb8690-32b7-4897-b22f-e1ee2978267b

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_4c.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_ConcatComparisonMap
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_cb.hex_74.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_AppendIsomorphism
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_89.hex_3d.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_append_isoObjZero_hom
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_3d.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_blowupMorphism
import Theorems.hex_24.hex_76.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_boundary
import Theorems.hex_8e.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_center
import Theorems.hex_ce.hex_70.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_ideal
import Theorems.hex_42.hex_60.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_length
import Theorems.hex_f4.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_d9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toBlowupSequenceData
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_05.hex_ca.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toSequenceOfBlowups_isomorphic_of_iso
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_7f.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_schemeAt_of_le_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_a0.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_trans
import Theorems.hex_4f.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChangeTowerObjZeroIso_hom
import Theorems.hex_90.hex_85.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_blowupMorphism
import Theorems.hex_1a.hex_30.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_center
import Theorems.hex_85.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_isoObjZero_hom
import Theorems.hex_7d.hex_44.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_length
import Theorems.hex_16.hex_54.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_schemeAt
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.controlledTransform_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChangeTowerObjZeroIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_isoObjZero_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.exceptionalIdeal_id
attribute [local simp] FunctorialResolution.EmbeddedResolution.idealSheafColon_ideal


section
universe u
open CategoryTheory AlgebraicGeometry
namespace FunctorialResolution.EmbeddedResolution
namespace BlowupSequenceData
private theorem appendObjIsoRight_hom {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (appendSchemeAtIsoOfLengthLt s t₁ t₂ e j i hij hj hjl).hom =
      eqToHom (append_schemeAt_eq_right_of_pos s t₁ hj hij) ≫ (e j hjl).hom ≫
        eqToHom (append_schemeAt_eq_right_of_pos s t₂ hj hij).symm := rfl
private theorem appendObjIsoRight_congr {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j j' i : ℕ) (h : j = j')
    (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hij' : i = s.length + j') (hj' : 0 < j') (hjl' : j' ≤ t₁.length) :
    appendSchemeAtIsoOfLengthLt s t₁ t₂ e j i hij hj hjl = appendSchemeAtIsoOfLengthLt s t₁ t₂ e j' i hij' hj' hjl' := by
  subst h
  rfl
private theorem appendObjIso_hom_of_le {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (h : i ≤ s.length) (hi : i ≤ s.length + t₁.length) :
    (appendSchemeAtIso s t₁ t₂ e i hi).hom =
      eqToHom ((append_schemeAt_of_le_length s t₁ h).trans (append_schemeAt_of_le_length s t₂ h).symm) := by
  unfold appendSchemeAtIso
  simp only [dif_pos h, eqToIso.hom]
private theorem appendObjIso_eq_right_of_pos {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i j : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hi : i ≤ s.length + t₁.length) :
    appendSchemeAtIso s t₁ t₂ e i hi = appendSchemeAtIsoOfLengthLt s t₁ t₂ e j i hij hj hjl := by
  have hne : ¬ i ≤ s.length := by omega
  unfold appendSchemeAtIso
  rw [dif_neg hne]
  exact appendObjIsoRight_congr s t₁ t₂ e (i - s.length) j i (by omega) (by omega) (by omega)
    (by omega) hij hj hjl
end BlowupSequenceData
namespace MarkedBlowupSequenceData
end MarkedBlowupSequenceData
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.BlowupSequenceData
namespace FunctorialResolution.EmbeddedResolution.BlowupSequenceData
theorem _root_.solution {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (hzero : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (hmap : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (hcenter : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.append t₁).toSequenceOfBlowups.Isomorphic (s.append t₂).toSequenceOfBlowups := by
  have hlenc : (s.append t₁).length = (s.append t₂).length := by
    rw [append_length, append_length, hlen]
  refine toSequenceOfBlowups_isomorphic_of_iso (s.append t₁) (s.append t₂) hlenc
    (fun i hi => appendSchemeAtIso s t₁ t₂ e i (hi.trans_eq (append_length s t₁))) ?_ ?_ ?_
  · simp only [appendObjIso_hom_of_le s t₁ t₂ e 0 (Nat.zero_le s.length), append_isoObjZero_hom,
      eqToHom_trans_assoc]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (append_length s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · have h1 : i + 1 ≤ s.length := by omega
      simp only [appendObjIso_hom_of_le s t₁ t₂ e (i + 1) h1, appendObjIso_hom_of_le s t₁ t₂ e i hlt.le,
        append_blowupMorphism_of_lt_length s t₂ hlt, append_blowupMorphism_of_lt_length s t₁ hlt,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · subst heq
      have h0lt : 0 < t₁.length := by omega
      have h1le : 1 ≤ t₁.length := by omega
      have hm0 : (e 1 h1le).hom ≫ t₂.map 0 = t₁.map 0 ≫ (e 0 (Nat.zero_le _)).hom :=
        hmap 0 h0lt
      simp only [appendObjIso_eq_right_of_pos s t₁ t₂ e (s.length + 1) 1 rfl Nat.one_pos h1le, appendObjIsoRight_hom,
        appendObjIso_hom_of_le s t₁ t₂ e s.length le_rfl, append_blowupMorphism_length,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hm0, reassoc_of% hzero]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have hj3 : i - s.length < t₁.length := by omega
      simp only [appendObjIso_eq_right_of_pos s t₁ t₂ e (i + 1) (i - s.length + 1) (by omega) (by omega) (by omega),
        appendObjIso_eq_right_of_pos s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, appendObjIsoRight_hom,
        append_blowupMorphism_of_length_lt s t₂ hgt, append_blowupMorphism_of_length_lt s t₁ hgt,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (hmap (i - s.length) hj3)]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (append_length s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · simp only [appendObjIso_hom_of_le s t₁ t₂ e i hlt.le, append_center_of_lt_length s t₂ hlt,
        append_center_of_lt_length s t₁ hlt, ← Scheme.IdealSheafData.comap_comp, eqToHom_trans]
    · subst heq
      have h0lt : 0 < t₁.length := by omega
      have hz2 : t₁.isoZero.inv ≫ (e 0 (Nat.zero_le _)).hom = t₂.isoZero.inv := by
        rw [Iso.inv_comp_eq, ← hzero, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp only [appendObjIso_hom_of_le s t₁ t₂ e s.length le_rfl, append_center_length,
        ← Scheme.IdealSheafData.comap_comp, eqToHom_trans_assoc]
      rw [← hcenter 0 h0lt]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, hz2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have hj3 : i - s.length < t₁.length := by omega
      simp only [appendObjIso_eq_right_of_pos s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, appendObjIsoRight_hom,
        append_center_of_length_lt s t₂ hgt, append_center_of_length_lt s t₁ hgt,
        ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← hcenter (i - s.length) hj3]
      simp only [← Scheme.IdealSheafData.comap_comp]
end FunctorialResolution.EmbeddedResolution.BlowupSequenceData
