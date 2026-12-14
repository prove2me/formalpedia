-- Prove2me | Theorems.hex_45.hex_9a.Thm_SymQStab_Nine_exteriorHighMidCoeffLowBand
-- name    : SymQStab.Nine.exteriorHighMidCoeffLowBand
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T10:49:29.950879+00:00
-- url     : https://prove2.me/theorems/459a7fd5-2a21-5942-981f-6da712e13f30
-- title:
--   Exterior high-$\rho$ low band $\rho\in(15/16,99/100]$, $1/10<\max\hat g(i)<9/20$, $2/3<W_1\le 17/20$
-- statement:
--   ## Exterior high-$\rho$ low band $\rho\in(15/16,99/100]$ for mid-size top coefficient, $2/3<W_1(g)\le 17/20$
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone and not a dictator. Write $\hat g(i)=\mathbb{E}[g(x)x_i]$, $W_1(g)=\sum_i\hat g(i)^2$, and $F_9(t)=36t^2+126t^4+84t^6+9t^8$. Assume
--
--   $$\tfrac23<W_1(g)\le\tfrac{17}{20},\qquad \hat g(i)<\tfrac{9}{20}\ \forall i,\qquad \hat g(i_0)>\tfrac1{10}\ \text{for some } i_0,$$
--
--   and
--
--   $$\tfrac{15}{16}<\rho\le \tfrac{99}{100}.$$
--
--   Then $\mathbb{E}[F_9(T_\rho g)]<F_9(\rho)$.
--
--   This is exactly Claim 5a of the source (the section-relaxation cover of $[15/16,99/100]$). It is the remaining part of `SymQStab.Nine.exteriorHighMidCoeffMidBand`, whose sketch proves the range $\rho\in(99/100,\,1-2^{-16}]$ from the balanced Courtade–Kumar inequality $\mathbb{E}[h((1+T_\rho g)/2)]\ge h((1-\rho)/2)$ and the Parseval bound $\mathbb{E}[(1-|T_\rho g|)(1+|T_\rho g|-\rho^2)]\ge(1-\rho)(1+\rho-W_1\rho^2)$.
--
--   **Why a new idea is needed here.** With only $W_1\le 17/20$ and these two inequalities, the best possible bound (a linear program over the law of $g\,T_\rho g$ and the spectral weights) fails below $\rho\approx 0.985$: at $\rho=15/16$ it gives $\mathbb{E}[255-F_9(T_\rho g)]\ge 0.899\,(255-F_9(\rho))$ only. The source closes this band with section relaxations along the coordinate $i_0$ with $\hat g(i_0)\in(1/10,9/20)$, writing $g=x_{i_0}(1-A_+-A_-)+A_+-A_-$ as in the proved large-coefficient case of `SymQStab.Nine.exteriorHighLargeW1`, with a 1,717-leaf subcover of the parameter box.
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Proposition 4.29 (Claim 5), Claim 5a (1,717-leaf subcover of [15/16, 99/100]), Table 3 / Appendix G.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)

theorem SymQStab.Nine.exteriorHighMidCoeffLowBand :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 17 / 20 →
      (∀ i : Fin N, fc g {i} < 9 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 99 / 100 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by sorry
