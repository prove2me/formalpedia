-- Prove2me | Theorems.hex_1b.hex_aa.Thm_DynPrincipalAgent_HJB_Ih_time_continuity
-- name    : DynPrincipalAgent.HJB.Ih_time_continuity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:52:36.066693+00:00
-- url     : https://prove2.me/theorems/1baa400e-3759-5566-b967-5c6fb24601a6
-- title:
--   (2.12): $I^h$ is uniformly continuous in time with modulus $\Lambda_0\rho$
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$. Let $I^h(\theta;s,\cdot)$ be the inverse of $\partial_\alpha h(\theta;s,\cdot)$ (2.10), and let $\rho$ be the common modulus of continuity of Assumption 2.2 (iii). Then for all $s,s'\in[0,T]$ and $z\in\mathbb R$,
--   $$\big|I^h(\theta;s,z)-I^h(\theta;s',z)\big|\le\Lambda_0\,\rho(|s-s'|).$$
--
--   This is the statement of (2.12) that $I^h$ is uniformly continuous in $s$ with modulus of continuity $\Lambda_0\rho$, uniformly in $\theta$ and $z$. It follows from the uniform continuity of $\partial_\alpha h$ in time together with the lower bound $\partial_{\alpha\alpha}h\ge1/\Lambda_0$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.10)-(2.12), p. 9, with Assumption 2.2 (ii)-(iii), p. 8.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem Ih_time_continuity {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s s' : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) (hs' : s' ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z - M.Ih θ s' z| ≤ M.Λ₀ * M.ρ |s - s'| := by sorry
end DynPrincipalAgent.HJB
