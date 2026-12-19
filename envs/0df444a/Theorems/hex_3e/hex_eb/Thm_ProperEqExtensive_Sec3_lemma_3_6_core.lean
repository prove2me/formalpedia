-- Prove2me | Theorems.hex_3e.hex_eb.Thm_ProperEqExtensive_Sec3_lemma_3_6_core
-- name    : ProperEqExtensive.Sec3.lemma_3_6_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:25:52.679481+00:00
-- url     : https://prove2.me/theorems/3eebf17c-873e-5a99-aac3-0f1f9ff334f0
-- title:
--   Lemma 3.6 core: $1-\langle w,z^*\rangle-2t^*\le-(1-\epsilon N(1+\|w\|_1))\lambda_\bot$
-- statement:
--   This is the key inequality in the proof of Lemma 3.6 (the "no partition" case of the Partition reduction).
--
--   Let $w\in\mathbb Z^d$ and let
--
--   $$X=\{(t,z)\in[0,1]\times\mathbb R^d:\ \|z\|_\infty\le1-t,\ \langle w,z\rangle\le1-t\}.$$
--
--   Let $(s_j)_{j\in\iota}$ be $N=|\iota|$ points of $X$, let $\lambda$ be a probability vector on $\iota$, and let
--
--   $$x^*=(t^*,z^*)=\sum_j\lambda_js_j .$$
--
--   Suppose $s_b=\bot=(1,0)$ for some index $b$. Suppose also that, for some $\epsilon\ge0$, every $j\ne b$ satisfies at least one of
--
--   1. $\langle w,z_j\rangle\ge1$ (the strategies ranked above $\bot$), or
--   2. $\lambda_j\le\epsilon\,\lambda_b$ (the strategies ranked below $\bot$).
--
--   Then
--
--   $$1-\langle w,z^*\rangle-2t^*\ \le\ -\bigl(1-\epsilon N(1+\|w\|_1)\bigr)\,\lambda_b .$$
--
--   In particular, if $\epsilon N(1+\|w\|_1)<1$ and $\lambda_b>0$, then $1-\langle w,z^*\rangle-2t^*<0$. Player 2's payoff is affine in $y$ with slope proportional to this quantity, so an $\epsilon$-proper best response of player 2 puts weight at most $\epsilon$ on $y=1$. This is the conclusion $y^*\le\epsilon$ of Lemma 3.6.
--
--   The source writes the intermediate bound as $1-\langle w,z^*\rangle\le\lambda_{i^*}(1+\epsilon N\|w\|_1)$. Since $1-\langle w,z_j\rangle$ can be as large as $1+\|w\|_1$, the correct factor is $1+\|w\|_1$, as stated here. The conclusion of the source is unaffected.
--
--   **Formalization Note** Points are `Fin (d+1) → ℝ` with coordinate $0$ equal to $t$, and $\bot$ is `Pi.single 0 1`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 3.6 and its proof, p. 9 (PDF p. 11).

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem lemma_3_6_core {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (w : Fin d → ℤ)
    (s : ι → Fin (d + 1) → ℝ) (hs : ∀ j, s j ∈ partX w) (lam : ι → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hsum : ∑ j, lam j = 1)
    (x : Fin (d + 1) → ℝ) (hx : x = ∑ j, lam j • s j) (b : ι) (hb : s b = Pi.single 0 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ∀ j, j ≠ b → 1 ≤ wz w (s j) ∨ lam j ≤ ε * lam b) :
    1 - wz w x - 2 * x 0 ≤ -(1 - ε * Fintype.card ι * (1 + wnorm1 w)) * lam b := by sorry

end ProperEqExtensive.Sec3
