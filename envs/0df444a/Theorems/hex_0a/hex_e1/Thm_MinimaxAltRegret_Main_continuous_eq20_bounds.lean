-- Prove2me | Theorems.hex_0a.hex_e1.Thm_MinimaxAltRegret_Main_continuous_eq20_bounds
-- name    : MinimaxAltRegret.Main.continuous_eq20_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:01:14.055416+00:00
-- url     : https://prove2.me/theorems/0ae1de86-17a4-4a82-b905-488db9432bc9
-- title:
--   From inequality (20) to the three continuous upper bounds
-- statement:
--   Let $d\ge1$ and $T\ge1$ be integers and let $B$ be a real number satisfying the trivial bound $B\le 4T$ and the family of inequalities (20),
--
--   $$B\le 4T\delta+10\,d\log\frac1\delta\qquad\text{for every }0<\delta<1 .$$
--
--   Then $B$ satisfies all three upper bounds collected in `continuousUpperBounds`, namely $B\le 4T$, inequality (20) itself, and
--
--   $$B\le 14\,d\log\Bigl(1+\frac Td\Bigr).$$
--
--   This is the final parameter choice in the proof of Theorem 4.2: the paper takes $\delta=d/T$ when $T\ge 2d$ and uses $B\le 4T$ otherwise; the uniform constant $14$ is obtained from the choice $\delta=d/(T+d)$ together with $\log(1+x)\ge x/(1+x)$. It is a purely real-analytic step shared by Option I and Option II.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 13 (PDF p. 14), proof of Theorem 4.2, Eq. (20) and the choice of delta

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem continuous_eq20_bounds (d T : ℕ) (hd : 0 < d) (hT : 0 < T) (B : ℝ)
    (h4 : B ≤ 4*(T : ℝ))
    (h20 : ∀ δ : ℝ, 0 < δ → δ < 1 → B ≤ 4*(T : ℝ)*δ + 10*(d : ℝ)*Real.log (1/δ)) :
    continuousUpperBounds d T B := by sorry
end MinimaxAltRegret.Main
