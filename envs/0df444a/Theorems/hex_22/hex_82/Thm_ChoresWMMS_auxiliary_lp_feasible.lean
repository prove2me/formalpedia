-- Prove2me | Theorems.hex_22.hex_82.Thm_ChoresWMMS_auxiliary_lp_feasible
-- name    : ChoresWMMS.auxiliary_lp_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:21:47.580176+00:00
-- url     : https://prove2.me/theorems/22822bd6-5493-5e85-b059-755fb7694220
-- title:
--   The auxiliary load LP $\min z$ is feasible (Lemma 4.3)
-- statement:
--   The auxiliary load LP is always feasible (proof of Lemma 4.3, sufficiency).
--
--   Let $N$ be a finite set of agents with positive weights $w_i>0$ and $M$ a finite set of chores with real normalized costs $c_{ih}$, and let $E_\rho\subseteq N\times M$ be a set of eligible edges. Suppose every chore has at least one eligible agent. Then there are a fractional assignment $x=(x_{ih})$ and a load parameter $z\ge0$ such that
--
--   1. $x_{ih}\ge0$ for all $i,h$, and $x_{ih}=0$ whenever $(i,h)\notin E_\rho$;
--   2. every chore is covered exactly once by eligible edges: $\displaystyle\sum_{i:(i,h)\in E_\rho}x_{ih}=1$ for every $h\in M$;
--   3. every load is within the scaled budget: $\displaystyle\sum_{h} c_{ih}x_{ih}\le z\,w_i$ for every $i\in N$.
--
--   In the proof of Lemma 4.3 this is the auxiliary program "minimize $z$" with these constraints. Its feasibility, together with LP strong duality, shows that $P\le\beta W$ for all dual-feasible pairs implies the restricted assignment LP is feasible with budget $\beta$. Every chore has an eligible edge in the source setting by the observation that the heaviest agent is eligible for all chores.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.3 (sufficiency), p. 7: 'Consider the following always-feasible auxiliary linear program, with a nonnegative load parameter z: minimize z subject to ∑_{i:(i,h)∈E_ρ} x_ih = 1 (h ∈ M), ∑_h c_ih x_ih ≤ z w_i (i ∈ N), x ≥ 0, z ≥ 0. It is feasible because each chore has an eligible edge, and sufficiently large z covers the resulting finite loads.'

import Mathlib

namespace ChoresWMMS

open Finset

theorem auxiliary_lp_feasible {N M : Type} [Fintype N] [Fintype M] [DecidableEq N]
    (E : N → M → Prop) [∀ i h, Decidable (E i h)] (c : N → M → ℝ) (w : N → ℝ)
    (hw : ∀ i, 0 < w i) (hE : ∀ h, ∃ i, E i h) :
    ∃ (x : N → M → ℝ) (z : ℝ), 0 ≤ z ∧ (∀ i h, 0 ≤ x i h) ∧ (∀ i h, ¬ E i h → x i h = 0) ∧
      (∀ h, ∑ i ∈ univ.filter (fun i => E i h), x i h = 1) ∧
      ∀ i, ∑ h, c i h * x i h ≤ z * w i := by sorry

end ChoresWMMS
