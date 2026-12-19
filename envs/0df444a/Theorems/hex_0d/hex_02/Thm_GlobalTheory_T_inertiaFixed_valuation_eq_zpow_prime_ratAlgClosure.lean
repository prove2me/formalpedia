-- Prove2me | Theorems.hex_0d.hex_02.Thm_GlobalTheory_T_inertiaFixed_valuation_eq_zpow_prime_ratAlgClosure
-- name    : GlobalTheory.T.inertiaFixed_valuation_eq_zpow_prime_ratAlgClosure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:42:51.738366+00:00
-- url     : https://prove2.me/theorems/0d02c492-7097-5ec5-bd7c-57f033bcafcf
-- title:
--   T: inertia Fixed valuation eq zpow prime rat Alg Closure
-- statement:
--   The T construction uses the inertia Fixed valuation eq zpow prime rat Alg Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixedValuationEqZpowPrimeRatAlgClosureStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaFixedValuationEqZpowPrimeRatAlgClosureStatement.lean#L6-L7

import Mathlib
import Definitions.hex_58.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeRatAlgClosure
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsDirichletCharacterSmoothed
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixedValuationEqZpowPrimeRatAlgClosureStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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

theorem GlobalTheory.T.inertiaFixed_valuation_eq_zpow_prime_ratAlgClosure : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ c : Ω, c ≠ 0 → (∀ s ∈ Ine (F := ℚ) A, s c = c) → ∃ k : ℤ, A.valuation c = A.valuation (l : Ω) ^ k := by sorry
