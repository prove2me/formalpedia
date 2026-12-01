-- Prove2me | Theorems.hex_27.hex_aa.Thm_DynPrincipalAgent_HJB_drift_exp_bound
-- name    : DynPrincipalAgent.HJB.drift_exp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:25.069366+00:00
-- url     : https://prove2.me/theorems/27aaa7eb-0d70-52a8-b8b1-91a297051446
-- title:
--   Drift bound $\lambda(f+H)\le\frac12\alpha^2-\frac12(\alpha-\lambda z)^2$
-- statement:
--   Let Assumption 2.2 hold. Fix a type $\theta$, a time $s\in[0,T]$, a payment $\eta\le C_0$ and a sensitivity $z\in\mathbb R$. Write $\alpha=I^h(\theta;s,z)$ for the agent's optimal effort, where $I^h(\theta;s,\cdot)$ is the inverse of $\partial_\alpha h(\theta;s,\cdot)$, and $H(\theta;s,z)=z\alpha-h(\theta;s,\alpha)$. Put $\lambda=\Lambda_0^{-3}$. Then
--   $$\lambda\big(f(\theta;s,\eta)+H(\theta;s,z)\big)\le\tfrac12\alpha^2-\tfrac12(\alpha-\lambda z)^2 .$$
--
--   Equivalently, $f(\theta;s,\eta)-h(\theta;s,\alpha)\le-\frac\lambda2z^2$. It combines $f\le-1/\Lambda_0<0$ with the coercivity bound $h(\theta;s,I^h(\theta;s,z))\ge z^2/(2\Lambda_0^3)$, a consequence of $1/\Lambda_0\le\partial_{\alpha\alpha}h\le\Lambda_0$ and $h(\theta;s,0)=0\le h$.
--
--   This is the drift condition that makes $\exp\big(-\lambda(\mathcal X_s-\mathcal X_{\tau_i})\big)$ a supermartingale under the Girsanov measure $\mathbb P^{\zeta,Z}$. Here $\mathcal X$ is an agent's forward utility (2.14), whose $\mathbb P^{\zeta,Z}$-drift is $-(f+H-Z\alpha)$. It feeds the one-agent quitting estimate behind Proposition 6.1 (i).
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Assumption 2.2 (p. 8), (2.10)-(2.12) (p. 10), used in the proof of Proposition 6.1 (i), Appendix p. 45.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem drift_exp_bound {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (θ : Θ) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) (z : ℝ) :
    (1 / M.Λ₀ ^ 3) * (M.f θ s η + M.H θ s z) ≤
      (1 / 2) * (M.Ih θ s z) ^ 2 - (1 / 2) * (M.Ih θ s z - (1 / M.Λ₀ ^ 3) * z) ^ 2 := by sorry
end DynPrincipalAgent.HJB
