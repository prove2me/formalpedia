-- Prove2me | Theorems.hex_2d.hex_50.Thm_ProperEqExtensive_Sec4_telescope_util_mono
-- name    : ProperEqExtensive.Sec4.telescope_util_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:43:24.559254+00:00
-- url     : https://prove2.me/theorems/2d501a41-f269-514b-9d3c-0d01d187f0e4
-- title:
--   Lemma 4.4, claim 1: weakly improving swaps raise utility along the algorithm
-- statement:
--   Let $E$ be a real vector space, $f:E\to\mathbb R$ a linear functional (the utility $s\mapsto\langle u,s\rangle$), and $K\in\mathbb N$. Let $y_0,\dots,y_K\in E$ satisfy
--
--   $$y_{t+1}=y_t+p_t-q_t\qquad(0\le t<K),$$
--
--   where every step is weakly improving: $f(q_t)\le f(p_t)$. Then for every $n\le K$,
--
--   $$f(y_0)\le f(y_n).$$
--
--   This is item 1 of the inductive claims in the proof of Lemma 4.4. Before operation (6), $s\leftarrow s+s_{p_j}-s_{ja}$, one has $s_{ja}\preceq s_{p_j}$, so $\langle s,u\rangle$ only weakly increases along the algorithm. Since the algorithm ends at $s_\emptyset$, every vertex satisfies $\langle u,s\rangle\le\langle u,s_\emptyset\rangle$. This is part of the conclusion "by construction we have $s\preceq\min B_s$" used to define $S^*$ in Lemma 4.5.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.4, inductive claim 1 ("therefore, ⟨s,u⟩ only (weakly) increases"), p. 12 (PDF p. 14).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem telescope_util_mono {E : Type} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] ℝ)
    (K : ℕ) (y p q : ℕ → E) (hstep : ∀ t < K, y (t + 1) = y t + p t - q t)
    (hmono : ∀ t < K, f (q t) ≤ f (p t)) :
    ∀ n ≤ K, f (y 0) ≤ f (y n) := by sorry

end ProperEqExtensive.Sec4
