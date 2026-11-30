-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.haarParabolic_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:00:02.162001+00:00
-- url     : https://prove2.me/submissions/d457b922-f276-4af8-a083-55aac532291b

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Theorems.hex_cf.hex_19.Thm_GroundTheory_Automorphic_GodementJacquet_leviRatio_apply
import Theorems.hex_30.hex_9a.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_leviRatio
import Theorems.hex_54.hex_cd.Thm_GroundTheory_Automorphic_GodementJacquet_parabolicChart_leftModulus_parabolicMk
import Theorems.hex_4a.hex_e0.Thm_GroundTheory_Automorphic_GodementJacquet_comap_parabolicMeasure
import Theorems.hex_9f.hex_d5.Thm_GroundTheory_Automorphic_GodementJacquet_withDensity_map_equiv
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α]
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
variable {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ𝔪 : Measure (LeviIndex n β → F))
    (μ𝔫 : Measure (UnipotentIndex n β → F)) [μ𝔪.IsAddHaarMeasure] [μ𝔫.IsAddHaarMeasure] :
    haarParabolic (parabolicMeasure β μ𝔪 μ𝔫) =
      map (parabolicMkHomeomorph β)
        (((haarLevi β μ𝔪).withDensity fun m => (leviRatio β m : ℝ≥0∞)).prod μ𝔫) := by
  have hθ : Measurable fun m : levi F n β => (leviRatio β m : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp continuous_leviRatio).measurable
  have hρM := (leviChart (F := F) β).measurable_density
  show ((parabolicMeasure β μ𝔪 μ𝔫).comap (parabolicChart F n β).toFun).withDensity _ = _
  rw [comap_parabolicMeasure, ← Homeomorph.toMeasurableEquiv_coe,
    withDensity_map_equiv _ _ (parabolicChart F n β).measurable_density]
  congr 1
  have hfun : ((fun p : blockUpper F n β =>
      ((((parabolicChart F n β).leftModulus p)⁻¹ : ℝ≥0) : ℝ≥0∞)) ∘
        (parabolicMkHomeomorph β).toMeasurableEquiv) =
      fun z => (fun m : levi F n β => ((((leviChart β).leftModulus m)⁻¹ : ℝ≥0) : ℝ≥0∞) *
        (leviRatio β m : ℝ≥0∞)) z.1 * (1 : (UnipotentIndex n β → F) → ℝ≥0∞) z.2 := by
    funext z
    simp only [Function.comp_apply, Homeomorph.toMeasurableEquiv_coe, Pi.one_apply, mul_one]
    show ((((parabolicChart F n β).leftModulus (parabolicMk β z.1 z.2))⁻¹ : ℝ≥0) : ℝ≥0∞) = _
    rw [parabolicChart_leftModulus_parabolicMk, leviRatio_apply, ← ENNReal.coe_mul]
    congr 1
    have h1 := ((leviChart β).leftModulus_pos z.1).ne'
    have h2 := ((parabolicChart F n β).leftModulus_pos (leviIncl z.1)).ne'
    field_simp
  rw [hfun, ← prod_withDensity (f := fun m : levi F n β =>
      ((((leviChart β).leftModulus m)⁻¹ : ℝ≥0) : ℝ≥0∞) * (leviRatio β m : ℝ≥0∞))
      (hρM.mul hθ) measurable_one, withDensity_one]
  rw [show (fun m : levi F n β =>
      ((((leviChart β).leftModulus m)⁻¹ : ℝ≥0) : ℝ≥0∞) * (leviRatio β m : ℝ≥0∞)) =
      (fun m : levi F n β => ((((leviChart β).leftModulus m)⁻¹ : ℝ≥0) : ℝ≥0∞)) *
        (fun m : levi F n β => (leviRatio β m : ℝ≥0∞)) from rfl, withDensity_mul _ hρM hθ]
  rfl
end GroundTheory.Automorphic.GodementJacquet
