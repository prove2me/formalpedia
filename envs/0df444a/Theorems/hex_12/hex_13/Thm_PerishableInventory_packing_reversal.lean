-- Prove2me | Theorems.hex_12.hex_13.Thm_PerishableInventory_packing_reversal
-- name    : PerishableInventory.packing_reversal
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:13.662221+00:00
-- url     : https://prove2.me/theorems/1213f7c9-3f65-577d-911d-aaba558c83d7
-- title:
--   Introduction: reversing the order of the demands preserves the window packing and the total expiry of a fixed target
-- statement:
--   Let $m\ge1$ be the shelf life, $n\ge0$ a horizon, $s$ a real target, and $d_1,\dots,d_n$ real demands. In a collection of disjoint complete lifetime windows in periods $1,\dots,n$, the window that starts in period $i$ has surplus $s-(d_i+\dots+d_{i+m-1})$, and $P_n(s)$ is the largest total surplus over such collections, the empty collection included (eq. (1)). Let $\tilde d_k=d_{n+1-k}$, $k=1,\dots,n$, be the demands in reverse order. Then:
--
--   1. $P_n(s)$ computed on $d$ equals $P_n(s)$ computed on $\tilde d$.
--   2. If all demands are nonnegative and $s\ge0$, a store that starts empty, orders up to $s$ every period and serves demand oldest first has the same total expiry $\sum_{t=1}^nE_t$ on $d$ as on $\tilde d$.
--
--   This is the observation in the Introduction that, for a fixed target and a given sequence of demands, reversing their order preserves every window's surplus and hence the total expiry. It underlies the reversed store of Lemma 2 and inequality (6), whose expiry on a date depends only on that date's demand and later ones.
--
--   **Formalization Note** Periods are numbered from $0$, so the reversed sequence is `fun k => d (n - 1 - k)`, that is, $\tilde d_k=d_{n-1-k}$ for $k<n$; for $k\ge n$, truncated subtraction gives $d_0$, which no window in the first $n$ periods uses. $P_n(s)$ is `packing m n d (fun _ => s)` from `perishable_inventory_dynamics`, and the total expiry is the sum of `expiry` over periods $0,\dots,n-1$ under the FIFO dynamics defined there. Claim 1 holds for arbitrary real demands and targets. In claim 2, nonnegativity is assumed for the whole sequence $d_0,d_1,\dots$, although only the first $n$ demands matter.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Section 1 (Introduction), last paragraph: for a fixed target, reversing the order of the demands preserves every window's surplus and hence the total expiry; used in Online Appendix B.1, Step 1 of the proof of Lemma 2 and inequality (6).

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem packing_reversal (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s : ℝ) :
    packing m n d (fun _ => s) = packing m n (fun k => d (n - 1 - k)) (fun _ => s) ∧
      ((∀ k, 0 ≤ d k) → 0 ≤ s →
        ∑ t ∈ Finset.range n, expiry m d (fun _ => s) t =
          ∑ t ∈ Finset.range n, expiry m (fun k => d (n - 1 - k)) (fun _ => s) t) := by sorry

end PerishableInventory
