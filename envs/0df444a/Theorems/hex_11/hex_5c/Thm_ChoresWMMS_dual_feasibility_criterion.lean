-- Prove2me | Theorems.hex_11.hex_5c.Thm_ChoresWMMS_dual_feasibility_criterion
-- name    : ChoresWMMS.dual_feasibility_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:45:35.550437+00:00
-- url     : https://prove2.me/theorems/115ca04b-932b-5086-8861-d84fea99759f
-- title:
--   Dual feasibility criterion for the restricted assignment LP (Lemma 4.3)
-- statement:
--   This is the LP-duality characterization of feasibility for the restricted fractional assignment program used in the WMMS upper bound.
--
--   Let $N$ be a finite nonempty set of agents with weights $w_i$, and let $M$ be a finite set of chores with nonnegative normalized costs $c_{ih}\ge 0$. Fix an eligibility threshold $\rho$ and a target $\beta$. An edge $(i,h)$ is *eligible* if $c_{ih}\le \rho w_i$, and the eligible set is $E_\rho$. Assume every chore has at least one eligible agent. Consider the program
--   $$
--   \sum_{i:(i,h)\in E_\rho} x_{ih}=1\ \ (h\in M),\qquad \sum_{h:(i,h)\in E_\rho} c_{ih}x_{ih}\le \beta w_i\ \ (i\in N),\qquad x_{ih}\ge 0 .
--   $$
--   In the formal statement, $x$ is defined on all of $N\times M$ and is required to vanish off $E_\rho$. Then the program is feasible if and only if, for all multipliers $\lambda_i\ge 0$ and prices $p_h\ge 0$ satisfying
--   $$
--   p_h\le \lambda_i c_{ih}\qquad\text{for every }(i,h)\in E_\rho ,
--   $$
--   one has
--   $$
--   \sum_{h\in M} p_h\;\le\;\beta\sum_{i\in N}\lambda_i w_i .
--   $$
--
--   This is Lemma 4.3 of Nguyen–Elbassioni–Rothe. It reduces the existence of a fractional $\beta$-load assignment on eligible edges to a family of inequalities between total chore prices and weighted dual multipliers. That reduction is the entry point of their multiscale analysis, which gives the improved existential WMMS bound, and Section 4.1 of the mission paper relies on the same LP feasibility.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4.1.1, Lemma 4.3 (Dual feasibility criterion), eqs. (4)-(5), p. 5; mission resource companion to arXiv:2510.06581v2.

import Mathlib

namespace ChoresWMMS

open Finset

theorem dual_feasibility_criterion {N M : Type} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (w : N → ℝ) (c : N → M → ℝ) (ρ β : ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hel : ∀ h, ∃ i, c i h ≤ ρ * w i) :
    (∃ x : N → M → ℝ, (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ρ * w i < c i h → x i h = 0) ∧
      (∀ h, ∑ i, x i h = 1) ∧ ∀ i, ∑ h, c i h * x i h ≤ β * w i) ↔
    (∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * w i) := by sorry

end ChoresWMMS
