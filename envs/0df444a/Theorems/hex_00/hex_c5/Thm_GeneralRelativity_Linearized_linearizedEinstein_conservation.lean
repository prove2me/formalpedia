-- Prove2me | Theorems.hex_00.hex_c5.Thm_GeneralRelativity_Linearized_linearizedEinstein_conservation
-- name    : GeneralRelativity.Linearized.linearizedEinstein_conservation
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-10T17:30:52.198726+00:00
-- url     : https://prove2.me/theorems/00c51df8-0abc-5b5e-bde6-e2944eae1dfc
-- title:
--   Conservation of the linearized Einstein tensor
-- statement:
--   The linearized Einstein tensor is conserved. For a metric perturbation $h_{\mu\nu}$ around Minkowski space that is $C^3$ at the point $x$, its four-divergence with respect to the Minkowski metric vanishes,
--   $$\partial^\mu G^{(1)}{}_{\mu\nu} = \eta^{\mu\rho}\partial_\rho G^{(1)}{}_{\mu\nu} = 0,$$
--   for each fixed $\nu$. The contraction is with $\eta$, not with $g = \eta + h$: this is the first-order statement. It is the contracted Bianchi identity of the linearized theory, and its role is consistency: the left-hand side of the linearized field equations $G^{(1)}{}_{\mu\nu} = 8\pi T_{\mu\nu}$ is automatically divergence-free, so conservation of the matter stress-energy is a consequence of the equations rather than a condition imposed beside them. The identity is of third order in $h$, which is why $C^3$ is required of every component.
-- source:
--   Wald, General Relativity (1984), §4.4 — contracted Bianchi identity in linearized theory

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized GeneralRelativity.Metrics

theorem GeneralRelativity.Linearized.linearizedEinstein_conservation (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : ∀ a b, ContDiffAt ℝ 3 (fun z => P.h z a b) x) (ν : Fin 4) :
    ∑ μ : Fin 4, minkowskiMetric4 μ μ *
      CoordinateCurvature.coordDeriv μ (fun y => linearizedEinstein P y μ ν) x = 0 := by sorry
