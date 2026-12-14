-- Prove2me | Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing
-- name    : PerishableInventory.fifo_expiry_eq_packing
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T01:21:46.949709+00:00
-- url     : https://prove2.me/theorems/44c60038-1524-4581-92be-0382fdd14fe1
-- title:
--   Proposition 1 (FIFO expiry identity)
-- statement:
--   Consider a single perishable item whose units can be sold in $m\ge1$ consecutive periods, sold oldest first, with lost sales and immediate replenishment, starting from an empty store. Fix a nonnegative demand sequence $d_0,d_1,\dots$ and nonnegative targets (requests) $y_0,y_1,\dots$: in period $t$ the store orders $(y_t-I_t)^+$, where $I_t$ is its usable stock before ordering. Let $E_t$ be the number of units that expire at the end of period $t$.
--
--   The lifetime window that starts in period $i$ covers periods $i,\dots,i+m-1$, and its surplus is $y_i-Z_i$ with $Z_i=d_i+\cdots+d_{i+m-1}$. For $n\ge0$ let $\mathcal J_n$ be the family of sets of starting periods of pairwise disjoint windows that lie inside periods $0,\dots,n-1$ (the empty set included), and
--
--   $$P_n(y)=\max_{J\in\mathcal J_n}\sum_{i\in J}(y_i-Z_i).$$
--
--   Then, for every $n$,
--
--   $$\sum_{t=0}^{n-1}E_t=P_n(y).$$
--
--   This is the first claim of Proposition 1 of the paper: total expiry under any sequence of targets equals the largest total surplus of disjoint lifetime windows. It turns expiry, which depends on the ages of all units on hand, into a quantity computed from targets and demands alone, and it holds on every demand sequence.
--
--   **Formalization Note** Periods are indexed from $0$, so period $t$ here is period $t+1$ of the paper. The dynamics are those of the definition file `perishable_inventory_dynamics`: `expiry m d y t` is $E_t$ and `packing m n d y` is $P_n(y)$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 3.1, eq. (1) and Proposition 1 (FIFO Expiry), first sentence, p. 8; proof in Online Appendix A.2, pp. ec1-ec3.

import Mathlib
import Definitions.hex_90.hex_e1.Def_perishable_inventory_dynamics

namespace PerishableInventory

theorem fifo_expiry_eq_packing (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (hy : ∀ t, 0 ≤ y t)
    (n : ℕ) :
    ∑ t ∈ Finset.range n, expiry m d y t = packing m n d y := by sorry

end PerishableInventory
