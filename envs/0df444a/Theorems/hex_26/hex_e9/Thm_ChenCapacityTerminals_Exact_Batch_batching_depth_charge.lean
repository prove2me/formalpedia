-- Prove2me | Theorems.hex_26.hex_e9.Thm_ChenCapacityTerminals_Exact_Batch_batching_depth_charge
-- name    : ChenCapacityTerminals.Exact.Batch.batching_depth_charge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:13:14.148471+00:00
-- url     : https://prove2.me/theorems/26e9d6cd-8f29-51bf-9695-3150b6df1498
-- title:
--   Theorem 3.2: $\lceil\log_2 k\rceil$ halving levels and per-depth charge $\le 2k(1+U/\eta)$
-- statement:
--   This is the depth accounting in the proof of Theorem 3.2 (conditioned terminal batching).
--
--   **Depth of the halving recursion.** Let $k\ge 1$ be the number of terminals. Let $s_\ell$ bound the size of an active terminal list at depth $\ell$, with $s_0\le k$, and suppose each split halves a list: $s_{\ell+1}\le\lfloor(s_\ell+1)/2\rfloor$. Then
--   $$s_\ell\le\left\lceil\frac k{2^\ell}\right\rceil=\left\lfloor\frac{k+2^\ell-1}{2^\ell}\right\rfloor\quad\text{for every }\ell,\qquad s_{\lceil\log_2k\rceil}\le 1 .$$
--   So lists become singletons after $\lceil\log_2 k\rceil$ levels, and there are at most $1+\lceil\log_2 k\rceil$ depths.
--
--   **Charge per depth.** Let $\mathcal C_\ell$ be the nonempty calls at one depth, with label counts $|J_C|$. Suppose $\sum_C|J_C|\le k$ and $|\mathcal C_\ell|\le k$, and let $a=U/\eta\ge 0$. Then
--   $$2\sum_{C\in\mathcal C_\ell}\bigl(1+a|J_C|\bigr)\le 2k(1+a).$$
--   This is the paper's bound "$O(k)+2\sum_C(1+(U/\eta)|J_C|)=O(k(1+U/\eta))$". Multiplied by the number of depths, it gives the total size (5).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'split J into two halves ... The depth therefore costs at most O(k) + 2Σ_C(1 + (U/η)|J_C|) = O(k(1 + U/η)) ... There are at most 1 + ⌈log2 k⌉ depths. This proves (5).'

import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem batching_depth_charge (k : ℕ) (hk : 1 ≤ k) (s : ℕ → ℕ) (hs0 : s 0 ≤ k)
    (hstep : ∀ l, s (l + 1) ≤ (s l + 1) / 2)
    {ι : Type} (calls : Finset ι) (j : ι → ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hJ : calls.sum j ≤ k) (hC : calls.card ≤ k) :
    (∀ l, s l ≤ (k + 2 ^ l - 1) / 2 ^ l) ∧ s (Nat.clog 2 k) ≤ 1 ∧
    2 * (calls.sum fun C => (1 + a * j C)) ≤ 2 * k * (1 + a) := by sorry

end ChenCapacityTerminals.Exact.Batch
