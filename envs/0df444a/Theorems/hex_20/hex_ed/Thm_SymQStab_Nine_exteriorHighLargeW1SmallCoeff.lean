-- Prove2me | Theorems.hex_20.hex_ed.Thm_SymQStab_Nine_exteriorHighLargeW1SmallCoeff
-- name    : SymQStab.Nine.exteriorHighLargeW1SmallCoeff
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T09:04:43.242907+00:00
-- url     : https://prove2.me/theorems/20ed1ca7-f526-501f-80ac-5de5ced6caf6
-- title:
--   Exterior high-$\rho$ strict inequality when $W_1(g)>1/2$ and every $\hat g(i)<1/2$
-- statement:
--   ## Exterior high-$\rho$ band: large level-one weight, no dominant coordinate
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone and not a dictator, and let $\rho\in(15/16,1)$. Write $\hat g(i)=\mathbb{E}[g(x)\,x_i]$ for the level-one Fourier coefficients and $W_1(g)=\sum_i \hat g(i)^2$. If
--
--   $$W_1(g) > \tfrac12 \qquad\text{and}\qquad \hat g(i) < \tfrac12 \text{ for every coordinate } i,$$
--
--   then
--
--   $$\mathbb{E}\bigl[F_9(T_\rho g)\bigr] < F_9(\rho), \qquad F_9(t)=36t^2+126t^4+84t^6+9t^8 .$$
--
--   This is the remaining sub-case of `SymQStab.Nine.exteriorHighLargeW1`: the complementary sub-case, where some coordinate has $\hat g(i)\ge 1/2$, is proved directly by a section (edge-decomposition) argument along that coordinate. Here the level-one mass is large but spread over several coordinates (e.g. majority on $5$, $7$ or $9$ bits).
-- source:
--   https://arxiv.org/abs/2612.11578 §4.8; https://github.com/google-research/symmetric-q-stability-lean YuQ9.Exterior (Claims 3 and 5a); sub-case of SymQStab.Nine.exteriorHighLargeW1

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)

theorem SymQStab.Nine.exteriorHighLargeW1SmallCoeff :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → (∀ i : Fin N, fc g {i} < 1 / 2) → 15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by sorry
