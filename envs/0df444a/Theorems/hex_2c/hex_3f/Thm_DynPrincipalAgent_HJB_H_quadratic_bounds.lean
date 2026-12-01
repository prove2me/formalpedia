-- Prove2me | Theorems.hex_2c.hex_3f.Thm_DynPrincipalAgent_HJB_H_quadratic_bounds
-- name    : DynPrincipalAgent.HJB.H_quadratic_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:31:02.203672+00:00
-- url     : https://prove2.me/theorems/2c3f40db-d55a-58e8-9757-55f84d9b350d
-- title:
--   Quadratic bounds $0\le H(\theta;s,z)\le\frac{\Lambda_0}{2}z^2$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $s\in[0,T]$. Let $I^h(\theta;s,\cdot)$ be the inverse of $\partial_\alpha h(\theta;s,\cdot)$ and
--   $$H(\theta;s,z)=z\,I^h(\theta;s,z)-h\big(\theta;s,I^h(\theta;s,z)\big)=\sup_{\alpha\in\mathbb R}\big[\alpha z-h(\theta;s,\alpha)\big].$$
--   Then for every $z\in\mathbb R$
--   $$0\le H(\theta;s,z)\le\frac{\Lambda_0}{2}\,z^2 .$$
--
--   These are the bounds $0=H(\theta;s,0)\le H(\theta;s,z)$ and $|\partial_zH(\theta;s,z)|\le\Lambda_0|z|$ listed in (2.12), in integrated form. They give the quadratic growth of the agent's Hamiltonian. In particular, the drift $f(\theta;s,\eta_s)+H(\theta;s,Z_s)$ of a forward utility (2.14) is integrable in time whenever $\eta$ is bounded and $\int|Z|^2<\infty$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.11)-(2.12), p. 9.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem H_quadratic_bounds {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (θ : Θ) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    0 ≤ M.H θ s z ∧ M.H θ s z ≤ M.Λ₀ * z ^ 2 / 2 := by sorry
end DynPrincipalAgent.HJB
