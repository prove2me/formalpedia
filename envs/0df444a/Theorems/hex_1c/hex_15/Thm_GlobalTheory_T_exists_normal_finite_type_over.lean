-- Prove2me | Theorems.hex_1c.hex_15.Thm_GlobalTheory_T_exists_normal_finite_type_over
-- name    : GlobalTheory.T.exists_normal_finite_type_over
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:29:51.156478+00:00
-- url     : https://prove2.me/theorems/1c151a1d-5ef4-503f-89c5-891ed0fd8e7a
-- title:
--   T: exists normal finite type over
-- statement:
--   The T construction uses the exists normal finite type over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalFiniteTypeOverStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNormalFiniteTypeOverStatement.lean#L8-L9

import Mathlib
import Definitions.hex_14.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOver
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_normal_finite_type_over : ∀ (A B : Type) [CommRing A] [Algebra.EssFiniteType ℤ A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] (C : Subalgebra A B), Algebra.FiniteType A C → (∀ b : B, ∃ a ∈ C, ∃ s ∈ C, s ≠ 0 ∧ s * b = a) → ∃ C' : Subalgebra A B, C ≤ C' ∧ Algebra.FiniteType A C' ∧ IsIntegrallyClosed C' ∧ ∀ x ∈ C', IsIntegral C x := by sorry
