-- Prove2me | Theorems.hex_3e.hex_aa.Thm_ChoresWMMS_packing_promise_rounding
-- name    : ChoresWMMS.packing_promise_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:58:27.376591+00:00
-- url     : https://prove2.me/theorems/3eaa72bf-dfff-563f-8c99-220a5c3610d4
-- title:
--   Packing promise $\Rightarrow$ integral assignment with $c_i(A_i)\le\alpha(\rho,r)w_i$
-- statement:
--   The upper bound only needs the packing promise.
--
--   Let $m\ge1$ agents have weights $w_i>0$, and let $c_i(h)\ge0$ be costs of $n$ chores satisfying the **packing promise** (2): for each agent $i$ there is an integral assignment $(B^i_j)_j$ of all chores with
--   $$
--   c_i(B^i_j)\le w_j\qquad\text{for every } j .
--   $$
--   Then for every $1<\rho<r$ there is an integral assignment $\sigma$ of the chores with
--   $$
--   c_i\bigl(\sigma^{-1}(i)\bigr)\le\alpha(\rho,r)\,w_i\quad\text{for every agent } i,\qquad \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}.
--   $$
--
--   The source remarks that "the upper-bound proof works for any nonnegative matrix satisfying Equation (2), even if its normalized costs are strictly smaller than its weights". No common ordering of the rows, no common partition, and no exact WMMS values are needed. Applied to $c_i(h)=w_iv_i(h)/\mu_i$, this yields the $\alpha(\rho,r)$-WMMS allocation.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 3, p. 4: 'The upper-bound proof works for any nonnegative matrix satisfying Equation (2) ... We refer to this hypothesis as the packing promise'; Theorem 4.8 (p. 9) and Lemma 4.9 with L_i = β w_i, b_i = ρ w_i (p. 10).

import Mathlib

namespace ChoresWMMS

open Finset

theorem packing_promise_rounding {m n : ℕ} [NeZero m] (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (c : Fin m → Fin n → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : Fin n → Fin m, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) :
    ∃ σ : Fin n → Fin m, ∀ i, ∑ h ∈ univ.filter (fun h => σ h = i), c i h ≤
      (ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) * w i := by sorry

end ChoresWMMS
