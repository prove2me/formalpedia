-- Prove2me | Theorems.hex_47.hex_60.Thm_MindUpload_CounterWrap_exactTotalsFromWrappedIntervals
-- name    : MindUpload.CounterWrap.exactTotalsFromWrappedIntervals
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T22:30:47.422355+00:00
-- url     : https://prove2.me/theorems/47601775-1c58-5a88-8a50-85d178609844
-- title:
--   Exact total work compatible with a wrapping counter and interval budgets
-- statement:
--   A simulation benchmark records successive readings of a monotonically increasing work counter that wraps modulo a fixed positive integer $M$. There are $n$ intervals between readings; the total number of increments in interval $i$ is an unknown nonnegative integer $d_i$. No resets occur. Independent interval budgets bound $d_i$ by $C_i$. Let $r_i$ be the least nonnegative residue of the change from the previous logged reading to the next. Assume $r_i\le C_i$ for all intervals; if this fails, the corresponding interval is inconsistent on its own. The logs thus constrain $d_i\bmod M=r_i$ and impose no other restrictions.
--
--   Prove the exact characterization: a proposed total $T$ across all intervals is compatible if and only if
--   $$T=\sum_i r_i+Mk\quad\text{for some integer }0\le k\le\sum_i\left\lfloor\frac{C_i-r_i}{M}\right\rfloor.$$
--   In particular there are no missing values within the indicated arithmetic progression, not just sharp lower and upper bounds. For example, modulo $8$, readings $(6,1,3)$ with interval budgets $(12,20)$ permit totals $5,13,21,29$ and no others. Here $k$ counts additional whole moduli beyond the least increments consistent with the readings; it is not necessarily the number of times the display passed through zero. This is an exact consistency audit for non-resetting modular counts with independent interval caps, not a method for recovering unlogged timing or diagnosing a reset.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace MindUpload.CounterWrap

theorem exactTotalsFromWrappedIntervals {n : ℕ} (M T : ℕ) (r C : Fin n → ℕ)
    (hM : 0 < M) (hr : ∀ i, r i < M) (hC : ∀ i, r i ≤ C i) :
    (∃ d : Fin n → ℕ, (∀ i, d i % M = r i ∧ d i ≤ C i) ∧ (∑ i, d i) = T) ↔
    ∃ k : ℕ, k ≤ (∑ i, (C i-r i)/M) ∧ T = (∑ i, r i)+M*k := by sorry

end MindUpload.CounterWrap
