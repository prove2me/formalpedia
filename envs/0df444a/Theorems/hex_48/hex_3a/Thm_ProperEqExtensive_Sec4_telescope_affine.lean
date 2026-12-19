-- Prove2me | Theorems.hex_48.hex_3a.Thm_ProperEqExtensive_Sec4_telescope_affine
-- name    : ProperEqExtensive.Sec4.telescope_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:41:42.753715+00:00
-- url     : https://prove2.me/theorems/483ab264-3d5d-5059-a549-fe231a7d98a3
-- title:
--   Lemma 4.4 bookkeeping: swap steps $s\leftarrow s+s_{p_j}-s_{ja}$ yield an affine combination
-- statement:
--   Let $E$ be a real vector space and $K\in\mathbb N$. Let $y_0,\dots,y_K$ be points of $E$ produced by the update
--
--   $$y_{t+1}=y_t+p_t-q_t\qquad(0\le t<K),$$
--
--   with all $p_t,q_t$ and the final point $y_K$ in a finite set $B\subseteq E$. Define, for $b\in B$,
--
--   $$c(b)=\mathbf 1[b=y_K]+\#\{t<K:\ q_t=b\}-\#\{t<K:\ p_t=b\}.$$
--
--   Then:
--
--   1. $y_0=\sum_{b\in B}c(b)\,b$ (an affine combination of $B$);
--   2. $\sum_{b\in B}c(b)=1$;
--   3. $|c(b)|\le K+1$ for every $b$.
--
--   This is the bookkeeping in the proof of Lemma 4.4. The algorithm repeatedly performs $s\leftarrow s+s_{p_j}-s_{ja}$ (operation (6)) at the at most $d$ decision points, until $s=s_\emptyset$. Each step adds and subtracts a single anchor $s_\sigma\in B_s$, so the starting vertex $s$ is an affine combination of $B_s$ with integer coefficients. These coefficients are bounded in terms of the number of steps; the paper's statement uses the bound $d$.
--
--   **Formalization Note** Here $p_t=s_{p_j}$, $q_t=s_{ja}$ and $y_K=s_\emptyset$. The coefficient bound comes out as $K+1$, which accounts for the extra unit on the final anchor.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.4 and its proof (operation (6) and the closing count of steps), p. 12 (PDF p. 14).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem telescope_affine {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : ℕ) (y p q : ℕ → E) (hstep : ∀ t < K, y (t + 1) = y t + p t - q t)
    (B : Finset E) (hyK : y K ∈ B) (hp : ∀ t < K, p t ∈ B) (hq : ∀ t < K, q t ∈ B) :
    y 0 = ∑ b ∈ B, ((if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card) • b ∧
      ∑ b ∈ B, ((if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card) = 1 ∧
      ∀ b, |(if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card| ≤ K + 1 := by sorry

end ProperEqExtensive.Sec4
