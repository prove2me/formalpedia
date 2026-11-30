-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.subsingleton_jacquetModule_comp_blockEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:46:09.96374+00:00
-- url     : https://prove2.me/submissions/a2e3b36d-f78a-4cde-80df-3b4ea4ad3a5d

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_94.hex_0d.Thm_GroundTheory_Automorphic_Parabolic_exists_blockEmb_of_mem_unipotentRadical
import Theorems.hex_a1.hex_53.Thm_GroundTheory_Automorphic_Parabolic_exists_split_blockExtend
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {δ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {U : Type*} [AddCommGroup U] [Module ℂ U]
    {τ : Representation ℂ (levi F n δ) U} (hτc : IsCuspidal τ) {a : Set.range δ}
    {ε : Fin (blockSize δ a) → ℕ} (hε : ∃ k l, ε k ≠ ε l) :
    Subsingleton (JacquetModule F (blockSize δ a) ε (τ.comp (blockEmb F δ a))) := by
  have h := hτc (blockExtend δ a ε) (exists_split_blockExtend hε)
  have hker : Representation.Coinvariants.ker
      (τ.comp (leviUnipotent F n δ (blockExtend δ a ε)).subtype) ≤
      Representation.Coinvariants.ker
        ((τ.comp (blockEmb F δ a)).comp (unipotentRadical F (blockSize δ a) ε).subtype) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨u, x⟩, rfl⟩
    obtain ⟨y, hy, hyu⟩ := exists_blockEmb_of_mem_unipotentRadical (u : levi F n δ)
      (Subgroup.mem_subgroupOf.1 u.2)
    have := Representation.Coinvariants.sub_mem_ker
      (ρ := (τ.comp (blockEmb F δ a)).comp (unipotentRadical F (blockSize δ a) ε).subtype)
      ⟨y, hy⟩ x
    simpa [hyu] using this
  have hzero : ∀ x : U, Representation.Coinvariants.mk
      ((τ.comp (blockEmb F δ a)).comp (unipotentRadical F (blockSize δ a) ε).subtype) x = 0 :=
    fun x => (Representation.Coinvariants.mk_eq_zero _).2
      (hker ((Representation.Coinvariants.mk_eq_zero _).1 (Subsingleton.elim _ _)))
  refine ⟨fun p q => ?_⟩
  obtain ⟨p, rfl⟩ := Representation.Coinvariants.mk_surjective _ p
  obtain ⟨q, rfl⟩ := Representation.Coinvariants.mk_surjective _ q
  rw [hzero p, hzero q]
end GroundTheory.Automorphic.Parabolic
