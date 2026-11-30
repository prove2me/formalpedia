-- Prove2me | Theorems.hex_42.hex_99.Thm_GlobalTheory_integral_of_forall_height_one
-- name    : GlobalTheory.integral_of_forall_height_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:27.171724+00:00
-- url     : https://prove2.me/theorems/4299e10d-5171-5c30-bbab-9dafc31174b7
-- title:
--   Global Theory: integral of forall height one
-- statement:
--   The Global Theory construction uses the integral of forall height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqAlgebraMapOfIntegralAtHeightOnePrimes.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqAlgebraMapOfIntegralAtHeightOnePrimes.lean#L9-L17

import Mathlib
import Definitions.hex_12.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegKrull
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAlgebraMapOfIntegralAtHeightOnePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators Matrix ComplexConjugate
open Polynomial
open GlobalTheory

theorem GlobalTheory.integral_of_forall_height_one :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
      (t : FractionRing R),
      (∀ (p : Ideal R) [p.IsPrime], p.height = 1 → ∃ a b : R, b ∉ p ∧
        t * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a) →
      ∃ a : R, algebraMap R (FractionRing R) a = t := by sorry
