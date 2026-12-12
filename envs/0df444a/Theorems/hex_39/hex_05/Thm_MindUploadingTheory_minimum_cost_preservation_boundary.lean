-- Prove2me | Theorems.hex_39.hex_05.Thm_MindUploadingTheory_minimum_cost_preservation_boundary
-- name    : MindUploadingTheory.minimum_cost_preservation_boundary
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:46:59.5938+00:00
-- url     : https://prove2.me/theorems/39056508-05d9-558c-a5eb-6709ca69bb6a
-- title:
--   Minimum-cost boundary with explicit feasible decoders
-- statement:
--   For a finite candidate set and a finite nonempty task set, feasibility of the explicit cell-risk constraints is necessary and sufficient for existence of a globally minimum-cost preservation boundary and a task-indexed family of optimal decoders meeting the tolerance. Robust-risk feasibility is exactly the displayed family of cell-risk inequalities. No optimum, decoder, or global risk bound is assumed.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C06-Main. Explicit model and conditions are stated in this proposal. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_c2.hex_37.Def_MUT_PreservationBoundary

namespace MindUploadingTheory

theorem minimum_cost_preservation_boundary
    {B Q W O A : Type} [Fintype B] [Fintype Q] [Nonempty Q]
    [Fintype W] [Fintype O] [Fintype A] [Nonempty A] [DecidableEq O]
    (m : MUTBoundaryModel B Q W O A) (ε : ℝ)
    (hp : ∀ q, IsFiniteLaw (m.mass q))
    (hl : ∀ q w a, 0 ≤ m.loss q w a)
    (hc : ∀ b, 0 ≤ m.cost b) :
    ((∃ b, ∀ q, mutBoundaryCellRisk m b q ≤ ε) ↔
      ∃ b, ∃ d : Q → O → A,
        mutBoundaryOptimal m ε b ∧
        (∀ q, mutBoundaryExpected m b q (d q) = mutBoundaryCellRisk m b q) ∧
        (∀ q, mutBoundaryExpected m b q (d q) ≤ ε)) ∧
    (∀ b, mutBoundaryRisk m b ≤ ε ↔ ∀ q, mutBoundaryCellRisk m b q ≤ ε) := by sorry

end MindUploadingTheory
