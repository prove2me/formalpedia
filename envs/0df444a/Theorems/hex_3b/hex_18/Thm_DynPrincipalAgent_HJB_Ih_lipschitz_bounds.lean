-- Prove2me | Theorems.hex_3b.hex_18.Thm_DynPrincipalAgent_HJB_Ih_lipschitz_bounds
-- name    : DynPrincipalAgent.HJB.Ih_lipschitz_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:52:36.21316+00:00
-- url     : https://prove2.me/theorems/3b18e540-b3ea-554e-98fa-11ae761077ae
-- title:
--   (2.12): $\frac1{\Lambda_0}\le\partial_zI^h\le\Lambda_0$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $s\in[0,T]$. Let $I^h(\theta;s,\cdot)$ be the inverse of $\partial_\alpha h(\theta;s,\cdot)$ (2.10). Then for all $z_2\le z_1$,
--   $$\frac{z_1-z_2}{\Lambda_0}\le I^h(\theta;s,z_1)-I^h(\theta;s,z_2)\le\Lambda_0\,(z_1-z_2).$$
--
--   This is the bound $0<\frac1{\Lambda_0}\le\partial_zI^h(\theta;s,z)\le\Lambda_0$ of (2.12), stated in difference form so that no differentiability of $I^h$ is needed. It is the inverse-function counterpart of $\frac1{\Lambda_0}\le\partial_{\alpha\alpha}h\le\Lambda_0$. It makes the agent's optimal effort a bi-Lipschitz function of the sensitivity $Z$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.10)-(2.12), p. 9, with Assumption 2.2 (ii)-(iii), p. 8.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem Ih_lipschitz_bounds {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) {z₁ z₂ : ℝ} (hz : z₂ ≤ z₁) :
    (z₁ - z₂) / M.Λ₀ ≤ M.Ih θ s z₁ - M.Ih θ s z₂ ∧
      M.Ih θ s z₁ - M.Ih θ s z₂ ≤ M.Λ₀ * (z₁ - z₂) := by sorry
end DynPrincipalAgent.HJB
