-- Prove2me | Theorems.hex_22.hex_d7.Thm_SymQStab_Nine_levelOneCapSmallCoeff
-- name    : SymQStab.Nine.levelOneCapSmallCoeff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T09:28:12.005805+00:00
-- url     : https://prove2.me/theorems/22d735f3-e50c-5195-9b46-1b0b07dda987
-- title:
--   Level-one cap $W_1(g)\le 2/3$ when every $|\hat g(i)|\le 1/10$
-- statement:
--   ## Level-one cap when every level-one coefficient is small
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be Boolean (no balance or monotonicity is assumed), with level-one Fourier coefficients $\hat g(i)=\mathbb{E}[g(x)\,x_i]$ and level-one weight $W_1(g)=\sum_i \hat g(i)^2$. If
--
--   $$|\hat g(i)|\le \tfrac1{10}\quad\text{for every } i,$$
--
--   then
--
--   $$W_1(g)\le \tfrac23 .$$
--
--   **Why it is true.** With $L=\sum_i \hat g(i)x_i$ one has $W_1(g)=\mathbb{E}[gL]\le \mathbb{E}|L|$ and $\mathbb{E}L^2=W_1(g)$. If $W_1(g)>2/3$, the normalized Rademacher sum $W=L/\sqrt{W_1(g)}$ has all coefficients at most $\bar\delta=(1/10)/\sqrt{2/3}<0.123$, and a Khintchine-type bound with a small-coefficient correction, e.g. $\mathbb{E}|W|\le\sqrt{2/\pi}\,\bigl(1+(\tfrac1{2\sqrt{1-\bar\delta^2}}-\tfrac18)\bar\delta^2\bigr)<0.803$, contradicts $\sqrt{W_1(g)}\le\mathbb{E}|W|$ since $\sqrt{2/3}>0.816$. The paper's envelope gives the sharper cap $W_1\le 131/200$ on this range.
--
--   This is used by `SymQStab.Nine.exteriorHighLargeW1SmallCoeff` to force a coefficient above $1/10$ once $W_1(g)>2/3$.
-- source:
--   https://arxiv.org/abs/2612.11578 Prop. 4.25(2), Table 6 and Lemma 4.31(2) (refined Peano–Stein–Fejér Khintchine bound); used by SymQStab.Nine.exteriorHighLargeW1SmallCoeff

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (IsBoolean)
open SymQStab.Structure (fc W1)

theorem SymQStab.Nine.levelOneCapSmallCoeff :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ),
      IsBoolean g → (∀ i : Fin N, |fc g {i}| ≤ 1 / 10) → W1 g ≤ 2 / 3 := by sorry
