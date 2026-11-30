-- Prove2me | Theorems.hex_07.hex_1b.Thm_P2M_GlobalTheory_T_isNilpotent_tmul_sub_tmul_of_const_on_fibres__47fb64a8b8f1
-- name    : P2M_GlobalTheory_T_isNilpotent_tmul_sub_tmul_of_const_on_fibres__47fb64a8b8f1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:33:19.745304+00:00
-- url     : https://prove2.me/theorems/071b5c25-a8e3-4f0c-a29b-251eb6b6fa46
-- title:
--   P2 M Global Theory T is Nilpotent tmul sub tmul of const on fibres  47fb64a8b8f1: P2 M Global Theory T is Nilpotent tmul sub tmul of const on fibres  47fb64a8b8f1
-- statement:
--   The P2 M Global Theory T is Nilpotent tmul sub tmul of const on fibres  47fb64a8b8f1 construction uses the P2 M Global Theory T is Nilpotent tmul sub tmul of const on fibres  47fb64a8b8f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNilpotentTmulSubTmulOfConstOnFibresStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsNilpotentTmulSubTmulOfConstOnFibresStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNilpotentTmulSubTmulOfConstOnFibres
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNilpotentTmulSubTmulOfConstOnFibresStatement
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

theorem P2M_GlobalTheory_T_isNilpotent_tmul_sub_tmul_of_const_on_fibres__47fb64a8b8f1 : ∀ (B A : Type) [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A] [Algebra.FiniteType ℂ A] (f : A), (∀ χ χ' : A →ₐ[ℂ] ℂ, (∀ b : B, χ (algebraMap B A b) = χ' (algebraMap B A b)) → χ f = χ' f) → IsNilpotent (f ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] f) := by sorry

alias «GlobalTheory».«T».«isNilpotent_tmul_sub_tmul_of_const_on_fibres'» := P2M_GlobalTheory_T_isNilpotent_tmul_sub_tmul_of_const_on_fibres__47fb64a8b8f1
