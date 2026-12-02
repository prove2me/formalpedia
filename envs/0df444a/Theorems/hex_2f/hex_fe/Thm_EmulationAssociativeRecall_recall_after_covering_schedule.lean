-- Prove2me | Theorems.hex_2f.hex_fe.Thm_EmulationAssociativeRecall_recall_after_covering_schedule
-- name    : EmulationAssociativeRecall.recall_after_covering_schedule
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T13:45:24.512639+00:00
-- url     : https://prove2.me/theorems/2ffef7d1-94b2-5db0-bc84-c7a48b328582
-- title:
--   Guaranteed associative recall with interval weight uncertainty and asynchronous updates
-- statement:
--   Use coordinates aligned with one target memory, with $S$ the sites whose signs disagree. The actual coupling matrix stays within componentwise error bounds around a nominal matrix. Suppose that for every row and every $|S|\le r$, its nominal aligned bias plus row sum exceeds twice the nominal sum over $S$ plus the whole row's uncertainty. Starting from at most $r$ errors, any finite sequence of single-site updates visiting every site ends at the target. A nonpositive local field writes an error.
-- source:
--   Original interval-weight recall exercise inspired by the asynchronous threshold dynamics in J. J. Hopfield, PNAS 79 (1982), pp. 2554–2556, https://doi.org/10.1073/pnas.79.8.2554 . The interval uncertainty, adversarial tie convention, and sufficient recovery certificate are specified for this exercise.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationAssociativeRecall
theorem recall_after_covering_schedule (n r : Nat) (bias : Fin n → ℝ)
    (weight error actual : Fin n → Fin n → ℝ)
    (hactual : ∀ i j, |actual i j - weight i j| ≤ error i j)
    (hmargin : ∀ (i : Fin n) (bad : Finset (Fin n)), bad.card ≤ r →
      2 * (∑ j ∈ bad, weight i j) + (∑ j, error i j) < bias i + ∑ j, weight i j)
    (start : Finset (Fin n)) (hstart : start.card ≤ r)
    (schedule : List (Fin n)) (hcover : ∀ i : Fin n, i ∈ schedule) :
    schedule.foldl (fun (bad : Finset (Fin n)) (i : Fin n) =>
      if 0 < bias i + (∑ j, if j ∈ bad then -(actual i j) else actual i j)
      then bad.erase i else insert i bad) start = ∅ := by sorry
end EmulationAssociativeRecall
