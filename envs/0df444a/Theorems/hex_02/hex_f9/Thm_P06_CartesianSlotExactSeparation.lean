-- Prove2me | Theorems.hex_02.hex_f9.Thm_P06_CartesianSlotExactSeparation
-- name    : P06_CartesianSlotExactSeparation
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T11:17:46.253374+00:00
-- url     : https://prove2.me/theorems/02f9ecba-8dbe-5bf5-85c3-16a539e07d3e
-- title:
--   Exact linear-slot degree three versus unrestricted-slot degree two for this Cartesian CNF
-- statement:
--   For the Cartesian disjunctive CNF formed from (x) ∧ (y) ∧ (¬x ∨ ¬y) and its disjoint copy on u,v, in the ordinary polynomial ring over Bool and with all thirteen native slots available (nine clause slots and four Boolean-axiom slots), zero-at-zero source certificates specializing to 1 have exact minimum total degree 3 when jointly linear in all slots and exact minimum degree 2 when slot nonlinearity is allowed. The degree-two witness is proved non-slot-linear; the degree-three witness is proved slot-linear. Bool is explicitly proved ring-equivalent to ZMod 2, while the lower-bound dual acts on the ordinary polynomial ring, not a Boolean quotient. This is specific to this Cartesian CNF refutation, not a lower bound for arbitrary CNFs or a P-vs-NP result.
-- source:
--   P06-11:20261217T082818Z:01 and P06-11:20261217T080818Z:01 research records. No novelty claim. Distinct from P06RepairSeparation.linear_and_unrestricted_optimal_dags, whose target is Boolean repair of ∏xᵢ² + ∏xᵢ.

import Definitions.hex_ba.hex_cb.Def_P06_CartesianSlotSeparation

theorem P06_CartesianSlotExactSeparation :
    ((∃ C : SlotPoly,
        dropSlots C = 0 ∧ sourceSpecialization C = 1 ∧
        C.totalDegree ≤ 3 ∧ HasSlotDegreeAtMostOne C) ∧
      (∀ C : SlotPoly,
        dropSlots C = 0 → sourceSpecialization C = 1 →
        C.totalDegree ≤ 2 → HasSlotDegreeAtMostOne C → False)) ∧
    ((∃ C : SlotPoly,
        dropSlots C = 0 ∧ sourceSpecialization C = 1 ∧ C.totalDegree ≤ 2) ∧
      (∀ C : SlotPoly,
        dropSlots C = 0 → sourceSpecialization C = 1 →
        C.totalDegree ≤ 1 → False)) := by sorry
