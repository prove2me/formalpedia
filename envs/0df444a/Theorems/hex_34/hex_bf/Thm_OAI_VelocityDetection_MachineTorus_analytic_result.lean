-- Prove2me | Theorems.hex_34.hex_bf.Thm_OAI_VelocityDetection_MachineTorus_analytic_result
-- name    : OAI.VelocityDetection.MachineTorus.analytic_result
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T09:44:26.316322+00:00
-- url     : https://prove2.me/theorems/34bfc494-9f9f-5a87-88cd-476174d5f81e
-- title:
--   Velocity-field detection of halting on the flat three-torus (Theorem 1.1, item 1)
-- statement:
--   For every viscosity $\nu>0$, every deterministic Turing machine $M$ (Mathlib's `TM0.Machine` with $b$ symbols and $N$ states, $b,N\neq 0$) and every input word $w$, the explicit force `OAI.VelocityDetection.MachineTorus.force` $\nu\, M\, w$ of this split has the following properties.
--
--   1. It is smooth on space-time and, at each time, is periodic: it factors through the covering map of the torus.
--   2. Its horizontal support lies, for all times, in the image of one compact set $K\subset(0,1)^2$.
--   3. Every space-time derivative of it is bounded on every finite time interval $[0,T]$.
--   4. There is a smooth velocity field $u$ in the torus solution class that solves the forced incompressible Navier-Stokes system with zero pressure; the third component of $u$ passes the pointwise detection event on the observation strip exactly when $M$ halts on $w$; and every competitor $(v,p)$ in the torus class solving the system with the same force has $v=u$ and $p=0$ for all $t\ge 0$.
--
--   This is the torus half of Theorem 1.1 of the paper, for the force written out in the definitions. Computability of the viscosity plays no role in this half and is not assumed. In Lean (namespace `OAI.VelocityDetection.MachineTorus`):
--
--   ```lean
--   theorem analytic_result (ν : ℝ) (hν : 0 < ν)
--       (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
--       ContDiff ℝ ∞ (uncurry (force ν M w)) ∧
--       (∀ t, FactorsThrough (force ν M w t) PeriodicSpace.cover) ∧
--       (∃ K : Set (Coord 2), IsCompact K ∧ (∀ X ∈ K, ∀ i, X i ∈ Ioo (0:ℝ) 1) ∧
--         ∀ t X, PeriodicSpace.cover (horizontal X) ∉ PeriodicSpace.cover '' K → force ν M w t X = 0) ∧
--       (∀ T d, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ X,
--         ‖iteratedFDeriv ℝ d (uncurry (force ν M w)) (t,X)‖ ≤ C) ∧
--       ∃ u : VectorField 3,
--         ContDiff ℝ ∞ (uncurry u) ∧ TorusClass.ComparisonClass u (fun _ _ => 0) ∧
--         NavierStokes ν u (fun _ _ => 0) (force ν M w) ∧
--         (Observation.torusEvent u ↔ (TM0.eval M w).Dom) ∧
--         ∀ (v : VectorField 3) (p : ScalarField 3), TorusClass.ComparisonClass v p →
--           NavierStokes ν v p (force ν M w) →
--           ∀ t ≥ 0, (∀ X, v t X = u t X) ∧ (∀ X, p t X = 0)
--   ```
--
--   **Definitions.** The solution class, the Navier-Stokes system and the observation event are those of the published bundle `Def_NavierStokesVelocity`; the force is defined in the definitions bundle `OAIQ539Nsv002` of this split.
--
--   **Used by.** The proof of `OAI.VelocityDetection.main_result` imports it.
--
--   The mathematics and the Lean code are OpenAI's: *Velocity-Field Detection of Computation in Forced Navier-Stokes Flows*, OpenAI Math Release, September 27, 2026, in the repository [github.com/openai/math](https://github.com/openai/math) (result family 376; paper [manuscript.pdf](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf); Lean in lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection at commit 3344da5, Apache License 2.0), ported to Lean 4.33.1 and Mathlib 0df444a.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release, September 27, 2026, https://github.com/openai/math (result family 376; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MachineTorus.lean (declaration OAI.VelocityDetection.MachineTorus.analytic_result)

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_a6.hex_bc.Def_VelocityDetectionPrograms
import Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineTorus
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators
open Turing Stacks ChartRouting
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem analytic_result (ν : ℝ) (hν : 0 < ν)
    (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    ContDiff ℝ ∞ (uncurry (force ν M w)) ∧
    (∀ t, FactorsThrough (force ν M w t) PeriodicSpace.cover) ∧
    (∃ K : Set (Coord 2), IsCompact K ∧ (∀ X ∈ K, ∀ i, X i ∈ Ioo (0:ℝ) 1) ∧
      ∀ t X, PeriodicSpace.cover (horizontal X) ∉ PeriodicSpace.cover '' K → force ν M w t X = 0) ∧
    (∀ T d, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ X,
      ‖iteratedFDeriv ℝ d (uncurry (force ν M w)) (t,X)‖ ≤ C) ∧
    ∃ u : VectorField 3,
      ContDiff ℝ ∞ (uncurry u) ∧ TorusClass.ComparisonClass u (fun _ _ => 0) ∧
      NavierStokes ν u (fun _ _ => 0) (force ν M w) ∧
      (Observation.torusEvent u ↔ (TM0.eval M w).Dom) ∧
      ∀ (v : VectorField 3) (p : ScalarField 3), TorusClass.ComparisonClass v p →
        NavierStokes ν v p (force ν M w) →
        ∀ t ≥ 0, (∀ X, v t X = u t X) ∧ (∀ X, p t X = 0) := by
  sorry

end VelocityDetection.MachineTorus
end

end OAI
end
