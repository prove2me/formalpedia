-- Prove2me | Theorems.hex_00.hex_c6.Thm_GlobalTheory_integralClosure_finiteType_of_charZero
-- name    : GlobalTheory.integralClosure_finiteType_of_charZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:50.034055+00:00
-- url     : https://prove2.me/theorems/00c69440-ee6b-5c70-ba15-f65a006346d5
-- title:
--   Global Theory: integral Closure finite Type of char Zero
-- statement:
--   The Global Theory construction uses the integral Closure finite Type of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureFiniteTypeOfCharZero.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureFiniteTypeOfCharZero.lean#L7-L26

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_d9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureFiniteTypeOfCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory

theorem GlobalTheory.integralClosure_finiteType_of_charZero :
    ∀ (k F K : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra k K]
      [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (d : ℕ) (u : Fin d → F),
      AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F],
      A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K),
      B = (integralClosure A K).restrictScalars k → Algebra.FiniteType k B := by sorry
