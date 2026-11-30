-- Prove2me | solution 1 for GroundTheory.LocalField.localReciprocity_symm_mk_of_le_maximalUnramifiedExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:45:39.598132+00:00
-- url     : https://prove2.me/submissions/7a760af0-7de7-4022-95ed-009c62a8c67b

import Mathlib
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Theorems.hex_10.hex_a8.Thm_GroundTheory_LocalField_localReciprocity_symm_mk_baseUnitsEquiv
import Theorems.hex_78.hex_3b.Thm_GroundTheory_LocalField_inertiaDegree_top_unramifiedDegree
import Theorems.hex_fc.hex_70.Thm_GroundTheory_LocalField_valuation_top_localClassFieldData
import Theorems.hex_80.hex_42.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocityAbEquiv_symm_of_unramified_of_valuation
import Theorems.hex_25.hex_91.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_relDeg_eq_iff
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_7e.hex_1a.Thm_GroundTheory_LocalField_restrictNormal_eq_maximalUnramifiedExtensionFrobenius_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution
    (hL : L ≤ maximalUnramifiedExtension K Ω) (x : Kˣ) :
    (localReciprocity L).symm (x : Kˣ ⧸ (normUnits K L).range) =
      Abelianization.of (unramifiedFrobenius K Ω L) ^ ord (x : K) := by
  haveI := isDiscreteModule_units (K := K) (Ω := Ω)
  set σ := (maximalUnramifiedExtensionFrobenius K Ω).liftNormal Ω with hσdef
  have hσ : σ.restrictNormal (maximalUnramifiedExtension K Ω) =
      maximalUnramifiedExtensionFrobenius K Ω := AlgEquiv.restrict_liftNormal _ _
  obtain ⟨a, rfl⟩ := (baseUnitsEquiv (K := K) (Ω := Ω)).surjective x
  rw [localReciprocity_symm_mk_baseUnitsEquiv]
  have hu : ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) ⊓
      (localClassFieldData K Ω).deg.ker ≤ (fixingOpenSubgroup L : Subgroup (Ω ≃ₐ[K] Ω)) := by
    rw [localClassFieldData_deg, ker_unramifiedDegree, coe_fixingOpenSubgroup]
    exact inf_le_right.trans (IntermediateField.fixingSubgroup_antitone hL)
  have hφ : (localClassFieldData K Ω).relDeg ⊤ ⟨σ, Subgroup.mem_top σ⟩ = Multiplicative.ofAdd 1 := by
    rw [ClassFieldData.relDeg_eq_iff, localClassFieldData_deg, inertiaDegree_top_unramifiedDegree,
      pow_one]
    exact (restrictNormal_eq_maximalUnramifiedExtensionFrobenius_iff σ).1 hσ
  rw [(localClassFieldData K Ω).reciprocityAbEquiv_symm_of_unramified_of_valuation le_top
    (classFieldAxiom_units K Ω) hu hφ a _ (valuation_top_localClassFieldData a), map_zpow]
  rfl
end GroundTheory.LocalField
