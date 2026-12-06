-- Prove2me | Theorems.hex_34.hex_ff.Thm_GeneralRelativity_Linearized_linearizedRiemann_gauge_invariant
-- name    : GeneralRelativity.Linearized.linearizedRiemann_gauge_invariant
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T22:18:12.832164+00:00
-- url     : https://prove2.me/theorems/34ff93fa-31c8-55e4-a029-9eba1e04b2b6
-- title:
--   Gauge invariance of the linearized Riemann tensor
-- statement:
--   Let $h_{\mu\nu}$ be a metric perturbation around Minkowski space and let $\xi^\mu$ be a $C^3$ vector field. An infinitesimal coordinate change $x^\mu \mapsto x^\mu - \xi^\mu(x)$ shifts the perturbation by the pure gauge term $$\delta h_{\mu\nu} = \partial_\mu\xi_\nu + \partial_\nu\xi_\mu.$$ Then the linearized Riemann tensor is unchanged, $$R^{(1)}_{\mu\nu\rho\sigma}[h + \delta h] = R^{(1)}_{\mu\nu\rho\sigma}[h],$$ at every point where $h$ is $C^2$ and $\xi$ is $C^3$. This is the statement that linearized curvature is a gauge-invariant object: coordinate changes move the metric perturbation but not the physics it carries. It follows because the pure-gauge term is a symmetrised derivative, and the curvature is built from antisymmetrised second derivatives.
-- source:
--   Wald, General Relativity (1984), §4.4; source tree gravitation/vendor/Gravitation/Relativity/General/Linearized

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized

theorem GeneralRelativity.Linearized.linearizedRiemann_gauge_invariant (P : MetricPerturbation)
    (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (hξ : ∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) x) (r s m n : Fin 4) :
    linearizedRiemann (gaugeTransform P ξ) x r s m n = linearizedRiemann P x r s m n := by sorry
