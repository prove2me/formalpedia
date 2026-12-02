-- Prove2me | Theorems.hex_0d.hex_da.Thm_EmulationTaskReadout_mixed_errors_task_decoder
-- name    : EmulationTaskReadout.mixed_errors_task_decoder
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T13:31:12.94895+00:00
-- url     : https://prove2.me/theorems/0ddaf422-3255-5274-8852-57822c2b62ef
-- title:
--   Exact recovery of task labels under both bit errors and erasures
-- statement:
--   Each underlying state has a binary record of length $n$ and a task label. The decoder sees a mask of at most $s$ erasures and a received word with at most $e$ discrepancies outside that mask. A single decoder can return the right label for every compatible state and observation if and only if any two differently labelled states have record distance strictly greater than $2e+s$. The decoder may abstain off the set of feasible observations.
-- source:
--   Task-labelled errors-and-erasures exercise based on the metric viewpoint of R. W. Hamming, Error Detecting and Error Correcting Codes (1950), Part II, pp. 154–156, https://doi.org/10.1002/j.1538-7305.1950.tb00463.x . The task labels and known masks are part of this exercise.

import Mathlib.InformationTheory.Hamming

namespace EmulationTaskReadout
theorem mixed_errors_task_decoder {X L : Type*} (n e s : Nat)
    (record : X → Fin n → Bool) (label : X → L) :
    (∃ decode : Finset (Fin n) → (Fin n → Bool) → Option L,
      ∀ (x : X) (mask : Finset (Fin n)) (y : Fin n → Bool), mask.card ≤ s →
        ((Finset.univ \ mask).filter (fun i => record x i ≠ y i)).card ≤ e →
        decode mask y = some (label x)) ↔
    (∀ x z : X, label x ≠ label z → 2 * e + s < hammingDist (record x) (record z)) := by sorry
end EmulationTaskReadout
