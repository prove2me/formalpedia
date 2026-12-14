-- Prove2me | Theorems.hex_38.hex_23.Thm_SymQStab_Nine_levelOneCapMidCoeff
-- name    : SymQStab.Nine.levelOneCapMidCoeff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T10:06:04.0661+00:00
-- url     : https://prove2.me/theorems/3823624c-9b30-5500-a692-988816fde93d
-- title:
--   Level-one cap: $|\hat g(i)|\le 9/20\Rightarrow W_1(g)\le 17/20$
-- statement:
--   ## Level-one cap for Boolean functions with level-one coefficients at most $9/20$
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be Boolean (no balance or monotonicity is assumed). Write $\hat g(i)=\mathbb{E}[g(x)\,x_i]$ and $W_1(g)=\sum_{i}\hat g(i)^2$. If
--
--   $$|\hat g(i)|\le \tfrac{9}{20}\quad\text{for every } i,$$
--
--   then
--
--   $$W_1(g)\le \tfrac{17}{20}.$$
--
--   **Idea (Stein / Peano–Fejér Khintchine bound).** Put $L=\sum_i \hat g(i)x_i$. Since $|g|=1$, $W_1(g)=\mathbb{E}[gL]\le \mathbb{E}|L|$. If $W_1(g)>17/20$, the normalized Rademacher sum $W=L/\sqrt{W_1(g)}$ has maximal weight $\delta\le \frac{9/20}{\sqrt{17/20}}<0.49$, and the refined Fejér cap
--   $$\mathbb{E}|W|\le\sqrt{2/\pi}\Bigl(1+\bigl(\tfrac{1}{2\sqrt{1-\delta^2}}-\tfrac18\bigr)\delta^2\Bigr)<0.89<\sqrt{17/20}$$
--   contradicts $\sqrt{W_1(g)}\le\mathbb{E}|W|$. (The paper's Table 6 even gives $W_1\le 161/200$ for $\max_i|\hat g(i)|\in(2/5,9/20]$.) This is the same mechanism as the proved sibling `SymQStab.Nine.levelOneCapSmallCoeff` ($|\hat g(i)|\le 1/10\Rightarrow W_1\le 2/3$), with a larger coefficient bound.
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Lemma 4.31(2) (refined Peano–Stein–Fejér cap, p. 36–37) and Table 6 / proof of Proposition 4.25 (Appendix G, p. 62–63).

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (IsBoolean)
open SymQStab.Structure (fc W1)

theorem SymQStab.Nine.levelOneCapMidCoeff :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ),
      IsBoolean g → (∀ i : Fin N, |fc g {i}| ≤ 9 / 20) → W1 g ≤ 17 / 20 := by sorry
