-- Prove2me | Theorems.hex_3b.hex_4d.Thm_Chemotaxis_Paper1_paperWaveOperator_lowerBarrierRaw_nonneg_chiNonpos_scaled
-- name    : Chemotaxis.Paper1.paperWaveOperator_lowerBarrierRaw_nonneg_chiNonpos_scaled
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:38:09.272133+00:00
-- url     : https://prove2.me/theorems/3b4dc48a-06fa-53ae-a0a9-5349bc50147b
-- title:
--   Conditional scaled lower-barrier inequality for nonpositive sensitivity
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real chemotaxis parameter tuple, with $m,\alpha,\gamma\ge 1$. Assume that the sensitivity satisfies $\chi\le 0$ and that $\alpha\le m+\gamma-1$. For real decay rates $\kappa$ and $\widetilde\kappa$, require $0<\kappa<1$, $\kappa<\widetilde\kappa$, and $\widetilde\kappa\le\min\{(1+\alpha)\kappa,m\kappa+1/2,1\}$. The real wave speed is $c=\kappa+\kappa^{-1}$, and the normalization level in these structural conditions is one.
--
--   Let $Q\ge 1$ be a real trapping scale and $T$ a real time horizon. Let $q$ be a real-valued function of real time and space. For every $s\in[0,T]$, assume that $q(s,\cdot)$ is continuous and uniformly bounded on $\mathbb R$ and that $0\le q(s,y)\le U_{\kappa,Q}^{\mathrm{sc}}(y)$ for every $y\in\mathbb R$, where $U_{\kappa,Q}^{\mathrm{sc}}$ is the scaled upper barrier at rate $\kappa$ and scale $Q$. Require a real amplitude $D\ge 1$ with $D>(1+|\chi|K_{p,Q,\kappa,\widetilde\kappa})/d_{c,\widetilde\kappa}$, where $K_{p,Q,\kappa,\widetilde\kappa}$ is the scaled subsolution constant and $d_{c,\widetilde\kappa}$ is the speed denominator. Set $W(y)=e^{-\kappa y}-De^{-\widetilde\kappa y}$. At any $t\in[0,T]$, let $V$ be the frozen elliptic Green potential of $q(t,\cdot)^\gamma$ for the kernel $e^{-|y|}/2$. Under these assumptions, for every real $x>\log D/(\widetilde\kappa-\kappa)$ one has
--
--   $$
--   \left[W''+cW'-\chi mW^{m-1}V'W'+W\bigl(1-\chi W^{m-1}V-W^\alpha+\chi W^{m+\gamma-1}\bigr)\right](x)\ge 0,
--   $$
--
--   where primes denote spatial derivatives and $\log$ is the natural logarithm.
--
--   This conditional inequality supplies the lower-barrier sign of the frozen wave residual on the positive branch of the untruncated exponential profile, at each time in the trapping interval. It does not cover the zero crossing.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityScaledPlateauOperatorNatural.lean, lines 132-269, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_a0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityScaledPlateauOperatorNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.paperWaveOperator_lowerBarrierRaw_nonneg_chiNonpos_scaled
    (p : CMParams) {Q T c kappa kappaTilde D t x : ℝ}
    (hcond : PaperLemma42ExactConditions p c kappa kappaTilde 1)
    (hQ : 1 ≤ Q)
    (hD : paperScaledDMin p Q kappa kappaTilde c < D)
    (hD1 : 1 ≤ D)
    {q : ℝ → ℝ → ℝ} (htrap : InTimeWaveTrapSet kappa Q T q)
    (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hx : x ∈ Set.Ioi (lowerBarrierXMinus kappa kappaTilde D)) :
    0 ≤ paperWaveOperator p c (q t)
      (lowerBarrierRaw kappa kappaTilde D) x := by sorry
