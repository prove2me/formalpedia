-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSectionLocal.localSection_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:42.04933+00:00
-- url     : https://prove2.me/submissions/3b5e15cd-0a1d-40dd-a7e5-b8d588160e1a

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Theorems.hex_35.hex_63.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_add
import Theorems.hex_68.hex_2c.Thm_GroundTheory_Automorphic_GodementSectionLocal_localSection_smul
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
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
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped NNReal ValuativeRel
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.LocalField
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementSectionLocal
theorem _root_.solution {χ₁ χ₂ : Fˣ →* ℂˣ} (h₁ : Continuous χ₁) (h₂ : Continuous χ₂)
    {s : ℂ} (hs : -quasiCharExponent (χ₁ * χ₂⁻¹) < 2 * s.re) {ι : Type*} (t : Finset ι)
    {Φ : ι → (Fin 2 → F) → ℂ} (hΦ : ∀ i ∈ t, Φ i ∈ schwartzBruhat2 F) :
    localSection χ₁ χ₂ s (∑ i ∈ t, Φ i) = ∑ i ∈ t, localSection χ₁ χ₂ s (Φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using localSection_smul χ₁ χ₂ s 0 (0 : (Fin 2 → F) → ℂ)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      localSection_add h₁ h₂ hs (hΦ i (Finset.mem_insert_self i t))
        (sum_mem fun j hj ↦ hΦ j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hΦ j (Finset.mem_insert_of_mem hj)]
end GroundTheory.Automorphic.GodementSectionLocal
