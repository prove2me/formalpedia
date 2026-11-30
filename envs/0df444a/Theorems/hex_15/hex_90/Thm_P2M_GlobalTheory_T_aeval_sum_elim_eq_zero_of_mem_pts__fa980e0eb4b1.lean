-- Prove2me | Theorems.hex_15.hex_90.Thm_P2M_GlobalTheory_T_aeval_sum_elim_eq_zero_of_mem_pts__fa980e0eb4b1
-- name    : P2M_GlobalTheory_T_aeval_sum_elim_eq_zero_of_mem_pts__fa980e0eb4b1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:51:34.016262+00:00
-- url     : https://prove2.me/theorems/1590e9dc-1722-4e33-8262-05116754d292
-- title:
--   P2 M Global Theory T aeval sum elim eq zero of mem pts  fa980e0eb4b1: P2 M Global Theory T aeval sum elim eq zero of mem pts  fa980e0eb4b1
-- statement:
--   The P2 M Global Theory T aeval sum elim eq zero of mem pts  fa980e0eb4b1 construction uses the P2 M Global Theory T aeval sum elim eq zero of mem pts  fa980e0eb4b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/AevalSumElimEqZeroOfMemPtsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/AevalSumElimEqZeroOfMemPtsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_03.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPts
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPtsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_aeval_sum_elim_eq_zero_of_mem_pts__fa980e0eb4b1 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) → ∀ F : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℚ, (∀ g ∈ Γ, ∀ h ∈ Γ, MvPolynomial.aeval (Sum.elim (fun ij : ι × ι => g ij.1 ij.2) (fun ij : ι × ι => h ij.1 ij.2)) F = (0 : ℂ)) → ∀ (R : Type) [CommRing R] [Algebra ℚ R], ∀ x ∈ pts Γ R, ∀ y ∈ pts Γ R, MvPolynomial.aeval (Sum.elim (fun ij : ι × ι => x ij.1 ij.2) (fun ij : ι × ι => y ij.1 ij.2)) F = (0 : R) := by sorry

alias «GlobalTheory».«T».«aeval_sum_elim_eq_zero_of_mem_pts'» := P2M_GlobalTheory_T_aeval_sum_elim_eq_zero_of_mem_pts__fa980e0eb4b1
