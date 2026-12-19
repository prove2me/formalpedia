-- Prove2me | Theorems.hex_25.hex_74.Thm_GlobalTheory_T_exists_polynomial_eval_eq_of_inertia_fixed
-- name    : GlobalTheory.T.exists_polynomial_eval_eq_of_inertia_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:43:59.937569+00:00
-- url     : https://prove2.me/theorems/2574b897-2190-5a4b-9c13-18059b9f73b8
-- title:
--   T: exists polynomial eval eq of inertia fixed
-- statement:
--   The T construction uses the exists polynomial eval eq of inertia fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolynomialInertiaFixedEvalEqStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPolynomialInertiaFixedEvalEqStatement.lean#L6-L7

import Mathlib
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInertiaFixedEvalEq
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsDirichletCharacterSmoothed
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInertiaFixedEvalEqStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_polynomial_eval_eq_of_inertia_fixed : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω) (ζ u : Ω), (∀ s ∈ Ine (F := ℚ) A, s ζ = ζ → s u = u) → ∃ P : Polynomial Ω, (∀ s ∈ Ine (F := ℚ) A, ∀ d, s (P.coeff d) = P.coeff d) ∧ P.eval ζ = u := by sorry
