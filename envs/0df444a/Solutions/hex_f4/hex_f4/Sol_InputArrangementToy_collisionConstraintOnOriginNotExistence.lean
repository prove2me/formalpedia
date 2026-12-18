-- Prove2me | solution 1 for InputArrangementToy.collisionConstraintOnOriginNotExistence
-- status  : ACCEPTED   (prove)
-- author  : @zangetsu
-- created : 2026-12-18T02:30:11.579033+00:00
-- url     : https://prove2.me/submissions/25e5e7ab-a8b7-4dcd-9d59-7937d55e3fa4

-- Generated from InputArrangementToy.lean: solution for InputArrangementToy.collisionConstraintOnOriginNotExistence by skeleton subtraction
-- (Def-material, def-embedded, and other Node spans deleted; 2 inline helper(s) kept).
-- Target hoisted out of its namespace as top-level `solution` with 'open InputArrangementToy in'.
import Mathlib.Tactic
import Definitions.hex_1e.hex_b1.Def_InputArrangementToy
import Definitions.hex_69.hex_c5.Def_UniversalToy
import Definitions.hex_d1.hex_42.Def_ExtrapolationToy
import Definitions.hex_64.hex_9f.Def_ComposedInstrumentToy
import Definitions.hex_5d.hex_08.Def_Flattening
import Theorems.hex_18.hex_83.Thm_ComposedInstrumentToy_qUniversal
import Theorems.hex_f8.hex_3a.Thm_ComposedInstrumentToy_qViolated
import Theorems.hex_b2.hex_64.Thm_ComposedInstrumentToy_witnessOutsideClass

/-!
# InputArrangementToy — the input as a REAL arrangement; the minimum viable structure

ROOM AK follow-up (the user's "turn the artifact into Lean" request, refined through
three turns: "the existence of the input as a real thing, as a real arrangement of
the combined required filters"; and "find the minimum viable structure").

This file does NOT prove the general-grade atom and makes NO P vs NP claim. It:

  1. NAMES THE MINIMUM VIABLE STRUCTURE (Fig 13) — the smallest list of conditions
     under which "YES carries a checkable witness; NO carries nothing inside the
     class" is a REAL arrangement, not a counting artifact. Five conditions MV1-MV5.
  2. INSTANTIATES it with the banked finite model — ExtrapolationToy's toyTarget,
     the four affine machines, and ComposedInstrumentToy's eight honest masks.
  3. PROVES the arrangement is real: the YES witness is exhibited and checked; the
     NO side has no class-internal witness; the violating arrangement lies OUTSIDE
     the universally-certified class.
  4. STATES the collision test as a constraint on ORIGIN, not EXISTENCE (Room AK):
     the substrate forbids where the witness comes from, not that it exists.

FALSIFICATION DISCIPLINE (the user's point): a general-grade atom restricted to a
FAITHFUL finite sub-model must still work, so failure at this minimum, on a model
that carries the proven input-side asymmetry, legitimately excludes the candidate
(modus tollens). Success here certifies only the SHAPE at finite grade — never the
general atom (Fig 9 :60: the witness is the selection, the filter is not).

GRADE: TOY / finite model only. The general lift stays R3 / OWED. No lower bound
against any circuit class is attempted or banked. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

namespace InputArrangementToy

open UniversalToy
open ExtrapolationToy
open ComposedInstrumentToy

/-! ### 0. The concrete model (banked pieces, carried forward unchanged) -/



















/-! ### 1. MINIMUM VIABLE STRUCTURE — MV1..MV5, each proved on the concrete model -/













theorem mv5_violates : ¬ Q noArrangement := by
  simpa [noArrangement, violatingObject] using qViolated

theorem mv5_origin_external : ∀ i : Fin 8, noArrangement ≠ honestMask i := by
  intro i
  simpa [noArrangement, violatingObject] using (witnessOutsideClass i)

/-! ### 2. The non-producing verifier (carried) -/





/-! ### 3. CAPSTONE — the minimum viable structure is satisfied by one arrangement -/



end InputArrangementToy

open UniversalToy
open ExtrapolationToy
open ComposedInstrumentToy

open InputArrangementToy in
/-- The collision test, stated as Room AK's finding: the universal property holds
    across the class, the witness violates it and exists, but its ORIGIN is external.
    The substrate forbids where it comes from, not that it is. -/
theorem solution :
    (∀ i : Fin 8, Q (honestMask i)) ∧
    (∃ arr : Target, ¬ Q arr) ∧
    (∀ i : Fin 8, noArrangement ≠ honestMask i) := by
  exact ⟨qUniversal, ⟨noArrangement, mv5_violates⟩, mv5_origin_external⟩

/-! ### THE AXIOM AUDIT -/



