-- Prove2me | Theorems.hex_25.hex_5c.Thm_GeneralRelativity_Linearized_linearizedEinstein_gauge_invariant
-- name    : GeneralRelativity.Linearized.linearizedEinstein_gauge_invariant
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T22:19:14.842263+00:00
-- url     : https://prove2.me/theorems/255cdd49-3323-5c8f-acff-eadc3a596889
-- title:
--   Gauge invariance of the linearized Einstein tensor
-- statement:
--   For a metric perturbation $h_{\mu\nu}$ around Minkowski space and a $C^3$ vector field $\xi^\mu$, the pure gauge shift $\delta h_{\mu\nu} = \partial_\mu\xi_\nu + \partial_\nu\xi_\mu$ leaves the linearized Einstein tensor unchanged: $$G^{(1)}_{\mu\nu}[h + \delta h] = G^{(1)}_{\mu\nu}[h]$$ wherever $h$ is $C^2$ and $\xi$ is $C^3$. Since the linearized field equations are $G^{(1)}_{\mu\nu} = 8\pi T_{\mu\nu}$, this says that a coordinate change cannot create or destroy a gravitational field: only the gauge-invariant part of the perturbation is physical.
-- source:
--   Wald, General Relativity (1984), §4.4; source tree gravitation/vendor/Gravitation/Relativity/General/Linearized

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
open GeneralRelativity.Linearized

theorem GeneralRelativity.Linearized.linearizedEinstein_gauge_invariant (P : MetricPerturbation)
    (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (hξ : ∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) x) (i j : Fin 4) :
    linearizedEinstein (gaugeTransform P ξ) x i j = linearizedEinstein P x i j := by sorry
