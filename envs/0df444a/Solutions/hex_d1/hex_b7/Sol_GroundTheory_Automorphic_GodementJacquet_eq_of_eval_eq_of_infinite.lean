-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.eq_of_eval_eq_of_infinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:27:54.657139+00:00
-- url     : https://prove2.me/submissions/caa4da8f-c858-4a95-bd92-d1aaec9db692

import Mathlib
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Definitions.hex_38.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GJFERat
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
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {R₁ R₂ : RatFunc ℂ} {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ x ∈ S, R₁.eval (RingHom.id ℂ) x = R₂.eval (RingHom.id ℂ) x) : R₁ = R₂ := by
  classical
  set Q : ℂ[X] := R₁.num * R₂.denom - R₂.num * R₁.denom with hQdef
  have hne : R₁.denom * R₂.denom ≠ 0 := mul_ne_zero R₁.denom_ne_zero R₂.denom_ne_zero
  have hfin : {x : ℂ | (R₁.denom * R₂.denom).IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hne
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q ((hS.sdiff hfin).mono fun x hx => ?_)
    obtain ⟨hxS, hx0⟩ := hx
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_mul] at hx0
    have h1 : R₁.denom.eval x ≠ 0 := left_ne_zero_of_mul hx0
    have h2 : R₂.denom.eval x ≠ 0 := right_ne_zero_of_mul hx0
    have hx := h x hxS
    simp only [RatFunc.eval, eval₂_id] at hx
    rw [div_eq_div_iff h1 h2] at hx
    show eval x (R₁.num * R₂.denom - R₂.num * R₁.denom) = 0
    rw [eval_sub, eval_mul, eval_mul, hx, sub_self]
  rw [← RatFunc.num_div_denom R₁, ← RatFunc.num_div_denom R₂,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero R₁.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero R₂.denom_ne_zero), ← map_mul, ← map_mul]
  rw [hQdef, sub_eq_zero] at hQ0
  rw [hQ0]
end GroundTheory.Automorphic.GodementJacquet
