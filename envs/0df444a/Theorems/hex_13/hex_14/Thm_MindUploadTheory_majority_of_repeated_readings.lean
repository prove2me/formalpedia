-- Prove2me | Theorems.hex_13.hex_14.Thm_MindUploadTheory_majority_of_repeated_readings
-- name    : MindUploadTheory.majority_of_repeated_readings
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:38:30.916218+00:00
-- url     : https://prove2.me/theorems/1314bb61-1d08-511c-a88a-5db658c9fba5
-- title:
--   Majority vote recovers a reading with a bounded number of errors
-- statement:
--   A binary quantity with true value $b \in \{\mathrm{false},\mathrm{true}\}$ is read $2t+1$ times, giving readings $r_1,\dots,r_{2t+1}$. If at most $t$ readings differ from $b$, then the majority vote is correct:
--
--   $$\#\{k : r_k = \mathrm{true}\} > t \iff b = \mathrm{true}.$$
--
--   In the noisy-measurement pillar of the mind-upload.com program this states that repeating a measurement recovers the true value whenever fewer than half of the repetitions are corrupted.
--
--   **Formalization Note** Readings are `Fin (2 * t + 1) → Bool` and the vote is `decide (t < #{k | r k = true})`.
-- source:
--   mind-upload.com, Theoretical Research project page, section 'A formal program for theoretical mind uploading' (second edition), item T16, https://mind-upload.com/projects/theory/#formal-t16 .

import Mathlib.Data.Fintype.Card

namespace MindUploadTheory
theorem majority_of_repeated_readings (t : Nat) (b : Bool) (r : Fin (2 * t + 1) → Bool)
    (h : (Finset.univ.filter (fun k => r k ≠ b)).card ≤ t) :
    decide (t < (Finset.univ.filter (fun k => r k = true)).card) = b := by sorry
end MindUploadTheory
