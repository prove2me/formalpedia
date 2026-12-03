-- Prove2me | Theorems.hex_41.hex_bb.Thm_GlobalTheory_T_exists_algebraMap_eq_of_faithfullyFlat_includeLeft_eq_includeRight
-- name    : GlobalTheory.T.exists_algebraMap_eq_of_faithfullyFlat_includeLeft_eq_includeRight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T19:37:19.490921+00:00
-- url     : https://prove2.me/theorems/41bbf85a-e3b7-5624-94e4-10ff776ad2c3
-- title:
--   T: exists algebra Map eq of faithfully Flat include Left eq include Right
-- statement:
--   The T construction uses the exists algebra Map eq of faithfully Flat include Left eq include Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqIStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqIStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqI
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqIStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_algebraMap_eq_of_faithfullyFlat_includeLeft_eq_includeRight : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] (b : B), (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) b = (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) b → ∃ a : A, algebraMap A B a = b := by sorry
