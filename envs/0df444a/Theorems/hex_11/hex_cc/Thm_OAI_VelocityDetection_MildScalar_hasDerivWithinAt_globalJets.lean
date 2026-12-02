-- Prove2me | Theorems.hex_11.hex_cc.Thm_OAI_VelocityDetection_MildScalar_hasDerivWithinAt_globalJets
-- name    : OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T09:45:32.447026+00:00
-- url     : https://prove2.me/theorems/11cc8c1a-2e22-54ce-b36e-08398696d596
-- title:
--   OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets: intermediate lemma from OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.VelocityDetection.main_result`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Velocity-Field Detection of Computation in Forced Navier-Stokes Flows*, OpenAI Math Release, September 27, 2026, result family 376, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets` of [lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MildScalarGlobalJetsClamp.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MildScalarGlobalJetsClamp.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.VelocityDetection.MildScalar`, with `open scoped BigOperators Topology ContDiff`, `open Set Function Filter`, `open Set Function Filter MeasureTheory`, `open scoped Topology BigOperators ContDiff`, `open scoped Topology ContDiff BigOperators`, `open scoped Topology ContDiff ZeroAtInfty`, `open scoped Topology ContDiff ZeroAtInfty BigOperators`, `open scoped Topology`, `open TailSpace.Jets WeakVolterra`):
--
--   ```lean
--   theorem hasDerivWithinAt_globalJets (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
--       HasDerivWithinAt (globalJets hν W g a) (timeGenerator hν W g a t) (Ici (0:ℝ)) t
--   ```
--
--   **Definitions.** The statement is written with `OAI.VelocityDetection.MildScalar.E`, `OAI.VelocityDetection.MildScalar.SupportedData`, `OAI.VelocityDetection.TailSpace.Jets.Data`, `OAI.VelocityDetection.TailSpace.Jets.Index` and `OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets` (definitions bundle `OAIQ539Nsv000` of this split); `OAI.VelocityDetection.MildScalar.globalJets` and `OAI.VelocityDetection.MildScalar.timeGenerator` (definitions bundle `OAIQ539Nsv002` of this split); `OAI.VelocityDetection.Coord` and `OAI.VelocityDetection.TailSpace.compatible` (the published bundle `Def_NavierStokesVelocity`).
--
--   **Used by.** The proofs of `OAI.VelocityDetection.MachineCylinder.analytic_result` and `OAI.VelocityDetection.MachineCylinder.unique` of this split import it.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release, September 27, 2026, https://github.com/openai/math (result family 376; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MildScalarGlobalJetsClamp.lean (declaration OAI.VelocityDetection.MildScalar.hasDerivWithinAt_globalJets)

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002

section

attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

theorem hasDerivWithinAt_globalJets (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (globalJets hν W g a) (timeGenerator hν W g a t) (Ici (0:ℝ)) t := by
  sorry

end VelocityDetection.MildScalar
end

end OAI
end
