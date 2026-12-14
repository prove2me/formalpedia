-- Prove2me | Theorems.hex_23.hex_2b.Thm_SymQStab_Nine_exteriorHighMidCoeffLowBandSmallTop
-- name    : SymQStab.Nine.exteriorHighMidCoeffLowBandSmallTop
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T12:15:40.714053+00:00
-- url     : https://prove2.me/theorems/232b461b-2946-513d-a701-300709eff8b1
-- title:
--   Exterior low band $\rho\in(15/16,99/100]$, $1/10<\max\hat g(i)<7/20$, $2/3<W_1\le 17/20$
-- statement:
--   ## Exterior high-$\rho$ low band with small top coefficient, $\max_i\hat g(i)<7/20$
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone and not a dictator. Write $\hat g(i)=\mathbb{E}[g(x)x_i]$, $W_1(g)=\sum_i\hat g(i)^2$, and $F_9(t)=36t^2+126t^4+84t^6+9t^8$. Assume
--
--   $$\tfrac23<W_1(g)\le\tfrac{17}{20},\qquad \hat g(i)<\tfrac{7}{20}\ \forall i,\qquad \hat g(i_0)>\tfrac1{10}\ \text{for some } i_0,\qquad \tfrac{15}{16}<\rho\le \tfrac{99}{100}.$$
--
--   Then $\mathbb{E}[F_9(T_\rho g)]<F_9(\rho)$.
--
--   **Role.** This is the remaining part of `SymQStab.Nine.exteriorHighMidCoeffLowBand` (where the top coefficient is only assumed $<9/20$). The sketch of that theorem proves the case $\max_i\hat g(i)\ge 7/20$ by a section relaxation along the top coordinate with δ-independent polynomial multipliers. For $\max_i\hat g(i)<7/20$ the section size $\delta=(1-\hat g(i_0))/2$ exceeds $13/40$, and the same multiplier family fails near $\rho=15/16$. The source closes this region with a finer cover (Claim 5a).
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Proposition 4.29 (Claim 5), Claim 5a (section relaxations along the top coordinate on [15/16, 99/100]).

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)

theorem SymQStab.Nine.exteriorHighMidCoeffLowBandSmallTop :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 17 / 20 →
      (∀ i : Fin N, fc g {i} < 7 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 99 / 100 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by sorry
