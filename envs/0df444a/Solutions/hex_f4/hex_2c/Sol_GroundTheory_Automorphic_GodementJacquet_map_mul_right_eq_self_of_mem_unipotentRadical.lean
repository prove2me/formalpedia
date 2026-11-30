-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.map_mul_right_eq_self_of_mem_unipotentRadical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:28.050381+00:00
-- url     : https://prove2.me/submissions/201bc153-5cca-4274-8306-0e789993f107

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_8c.hex_93.Thm_GroundTheory_Automorphic_GodementJacquet_isOpen_leviIntegral
import Theorems.hex_f2.hex_d3.Thm_GroundTheory_Automorphic_GodementJacquet_isCompact_leviIntegral
import Theorems.hex_ed.hex_26.Thm_GroundTheory_Automorphic_GodementJacquet_exists_conj_mem_leviIntegral
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_b0.hex_2d.Thm_GroundTheory_Automorphic_Parabolic_isClosed_levi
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [MeasurableSpace (levi F n β)]
    [BorelSpace (levi F n β)] (μ : MeasureTheory.Measure (levi F n β)) [μ.IsHaarMeasure]
    {γ : Fin n → ℕ} {u : levi F n β} (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n γ) :
    MeasureTheory.Measure.map (· * u) μ = μ := by
  have : LocallyCompactSpace (levi F n β) :=
    isClosed_levi.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨t, ht⟩ := exists_conj_mem_leviIntegral hu
  let V : Subgroup (levi F n β) := (leviIntegral F n β).comap (MulAut.conj t).toMonoidHom
  have hVo : IsOpen (V : Set (levi F n β)) :=
    isOpen_leviIntegral.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hVc : IsCompact (V : Set (levi F n β)) := by
    have : (V : Set (levi F n β)) = (fun x => t⁻¹ * x * t) '' (leviIntegral F n β : Set _) := by
      ext x
      simp only [V, SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Set.mem_image]
      constructor
      · intro hx
        exact ⟨_, hx, by group⟩
      · rintro ⟨y, hy, rfl⟩
        convert hy using 1
        group
    rw [this]
    exact isCompact_leviIntegral.image ((continuous_const.mul continuous_id).mul continuous_const)
  have huV : u ∈ V := by
    simp only [V, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ht
  have hmeas : Measurable (· * u : levi F n β → levi F n β) := measurable_mul_const u
  have hpre : (· * u) ⁻¹' (V : Set (levi F n β)) = V := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun h => by simpa using V.mul_mem h (V.inv_mem huV), fun h => V.mul_mem h huV⟩
  have key := MeasureTheory.Measure.isMulLeftInvariant_eq_smul
    (MeasureTheory.Measure.map (· * u) μ) μ
  have hV0 : μ V ≠ 0 := hVo.measure_ne_zero μ ⟨1, V.one_mem⟩
  have hVT : μ V ≠ ⊤ := hVc.measure_lt_top.ne
  have hc : MeasureTheory.Measure.haarScalarFactor (MeasureTheory.Measure.map (· * u) μ) μ = 1 := by
    have h1 := congrArg (fun ν : MeasureTheory.Measure (levi F n β) => ν V) key
    simp only [MeasureTheory.Measure.smul_apply] at h1
    rw [MeasureTheory.Measure.map_apply hmeas hVo.measurableSet, hpre] at h1
    have : ((MeasureTheory.Measure.haarScalarFactor (MeasureTheory.Measure.map (· * u) μ) μ :
        NNReal) : ENNReal) = 1 := by
      rw [ENNReal.smul_def, smul_eq_mul] at h1
      have := (ENNReal.mul_eq_right hV0 hVT).1 h1.symm
      exact this
    exact_mod_cast this
  rw [key, hc, one_smul]
end GroundTheory.Automorphic.GodementJacquet
