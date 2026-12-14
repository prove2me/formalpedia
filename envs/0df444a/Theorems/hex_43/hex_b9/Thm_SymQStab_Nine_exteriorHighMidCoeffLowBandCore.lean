-- Prove2me | Theorems.hex_43.hex_b9.Thm_SymQStab_Nine_exteriorHighMidCoeffLowBandCore
-- name    : SymQStab.Nine.exteriorHighMidCoeffLowBandCore
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T13:14:12.546279+00:00
-- url     : https://prove2.me/theorems/43b937ef-79d0-5a73-a84b-d518445aa5de
-- title:
--   Exterior low band $\rho\in(15/16,99/100]$, core window $1/6<\max\hat g(i)<\tau(\rho)$, $2/3<W_1\le 17/20$
-- statement:
--   ## Exterior high-$\rho$ low band, core window $1/6<\max_i\hat g(i)<\tau(\rho)$
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone and not a dictator. Write $\hat g(i)=\mathbb{E}[g(x)x_i]$, $W_1(g)=\sum_i\hat g(i)^2$, and $F_9(t)=36t^2+126t^4+84t^6+9t^8$. Put $\tau(\rho)=\tfrac{33}{100}-\tfrac{11}{10}(\rho-\tfrac{15}{16})$, which decreases from $0.33$ to about $0.272$ on the band. Assume
--
--   $$\tfrac23<W_1(g)\le\tfrac{17}{20},\qquad \hat g(i)<\tau(\rho)\ \forall i,\qquad \hat g(i_0)>\tfrac16\ \text{for some } i_0,\qquad \tfrac{15}{16}<\rho\le \tfrac{99}{100}.$$
--
--   Then $\mathbb{E}[F_9(T_\rho g)]<F_9(\rho)$.
--
--   **Role.** This is the remaining part of `SymQStab.Nine.exteriorHighMidCoeffLowBandSmallTop`. The sketch of that theorem proves two cases. If some $\hat g(i)\ge\tau(\rho)$, a section relaxation along $i$ with $\rho$-dependent polynomial multipliers applies. If every $\hat g(i)\le 1/6$, a Khintchine bound gives $W_1\le 2/3$, which is excluded.
--
--   **Why this window is hard.** For each fixed $\rho$, the single-section quadratic relaxation fails below about $\beta^*(\rho)\approx0.32,0.29,0.27,0.26$ at $\rho=15/16,0.96,0.98,0.99$. Adding the level-one weight of the section function, or the balanced Courtade–Kumar constraint, does not help. The extremal configuration mimics a dictator on another coordinate. Excluding it needs the coefficient cap on the other coordinates through a Gaussian-stability-type argument. The source does this with a cover over boxes in $(\rho,\beta,W_1-\beta^2)$, using Khintchine-type Fourier cuts.
--
--   Natural examples in the window, such as $\mathrm{Maj}_7$ and $\mathrm{Maj}_9$, satisfy the inequality with a large margin: $(255-\mathbb{E}F_9)/(255-F_9(\rho))\ge1.5$.
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Proposition 4.29 (Claim 5), Claim 5a (section relaxations along the top coordinate on [15/16, 99/100]).

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)

theorem SymQStab.Nine.exteriorHighMidCoeffLowBandCore :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 17 / 20 →
      (∀ i : Fin N, fc g {i} < 33 / 100 - 11 / 10 * (ρ - 15 / 16)) →
      (∃ i : Fin N, 1 / 6 < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 99 / 100 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by sorry
