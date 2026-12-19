-- Prove2me | Theorems.hex_16.hex_2e.Thm_ProperEqExtensive_Sec3_partDelta_bounds
-- name    : ProperEqExtensive.Sec3.partDelta_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:08:23.515321+00:00
-- url     : https://prove2.me/theorems/162e8a3c-65df-5ce3-8bfe-54cc72f78c85
-- title:
--   Partition game: $|\delta|\le1/3$ on $X$, but $\delta(\bot,1)<0$
-- statement:
--   In the Partition construction of Theorem 3.3, take $w\in\mathbb Z^d$, the polytope
--
--   $$X=\{(t,z)\in[0,1]\times\mathbb R^d:\ \|z\|_\infty\le1-t,\ \langle w,z\rangle\le1-t\},$$
--
--   and the perturbation term
--
--   $$\delta(t,z,y)=\frac{y}{3(1+\|w\|_1)}\bigl(1-\langle w,z\rangle-2t\bigr).$$
--
--   Then:
--
--   1. for all $(t,z)\in X$ and $y\in[0,1]$, $|\delta(t,z,y)|\le\tfrac13$;
--   2. $\bot=(1,0)\in X$ and $\delta(\bot,1)=-\frac{1}{3(1+\|w\|_1)}<0$.
--
--   The proof of Lemma 3.4 asserts "$0\le\delta(t,z,y)\le1/3$ for all $(t,z,y)$". Item 2 shows that the lower bound $0\le\delta$ fails at $\bot$ when $y>0$. Item 1 gives the correct two-sided bound, with $\delta\ge-\frac{1}{3(1+\|w\|_1)}$ in fact. This is why the formal Lemma 3.4 on this platform excludes $y=1$ when $\|w\|_1=1$: there $\bot$ and $(0,z)$ with $\langle w,z\rangle=-1$ tie.
--
--   **Formalization Note** Points of $X$ are vectors `Fin (d+1) → ℝ` with coordinate $0$ equal to $t$; $\bot$ is `Pi.single 0 1`, and $\delta$ is `partDelta`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 3.3 (definition of δ) and proof of Lemma 3.4 ("0 ≤ δ(t,z,y) ≤ 1/3 for all (t,z,y)"), pp. 8-9 (PDF pp. 10-11).

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem partDelta_bounds {d : ℕ} (w : Fin d → ℤ) :
    (∀ v ∈ partX w, ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |partDelta w v y| ≤ 1 / 3) ∧
      Pi.single 0 1 ∈ partX w ∧ partDelta w (Pi.single 0 1) 1 < 0 := by sorry

end ProperEqExtensive.Sec3
