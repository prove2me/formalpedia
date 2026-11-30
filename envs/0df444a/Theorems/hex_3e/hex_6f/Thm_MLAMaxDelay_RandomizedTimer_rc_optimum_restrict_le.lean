-- Prove2me | Theorems.hex_3e.hex_6f.Thm_MLAMaxDelay_RandomizedTimer_rc_optimum_restrict_le
-- name    : MLAMaxDelay.RandomizedTimer.rc_optimum_restrict_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:09.764139+00:00
-- url     : https://prove2.me/theorems/3e6f9934-f195-4f23-b855-48c437a4f6b1
-- title:
--   Restricting the input does not increase the offline optimum
-- statement:
--   For every input $I$ and every set $A$ of request labels, the offline optimum of the restricted input $I|_A$ (only the requests of $I$ with labels in $A$) is at most the offline optimum of $I$:
--
--   $$\mathrm{OPT}(I|_A)\le\mathrm{OPT}(I).$$
--
--   Indeed every feasible schedule for $I$ remains feasible for $I|_A$ and clears subsets of its batches, so it costs no more. This is used to compare the zero-path-reduced input with the original one (p. 8: the preprocessing cannot increase the cost of any offline batch).
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Section 4.1, p. 8 (zero-cost preprocessing)

import Definitions.hex_0a.hex_3f.Def_MLAMaxDelay_RandomizedTimer_Model

namespace MLAMaxDelay.RandomizedTimer

theorem rc_optimum_restrict_le {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (A : Finset ℕ) :
    optimum T (restrictInput I A) ≤ optimum T I := by sorry

end MLAMaxDelay.RandomizedTimer
