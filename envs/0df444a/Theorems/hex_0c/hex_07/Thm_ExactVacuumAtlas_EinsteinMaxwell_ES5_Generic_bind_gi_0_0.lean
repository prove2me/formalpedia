-- Prove2me | Theorems.hex_0c.hex_07.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Generic_bind_gi_0_0
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.bind_gi_0_0
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:58:57.899323+00:00
-- url     : https://prove2.me/theorems/0c07e430-0268-4aec-9519-a00001c1aa00
-- title:
--   Generic binding of gi component (0, 0)
-- statement:
--   Generic binding of gi component (0, 0)
--
--   Under ESData R B D A H W Φ Ψ: the component of esMetric / esInverse / esFaraday (according to gi) at (0, 0) equals the normalised table gG / giG / FG on esDomain R (Set.EqOn).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 一般拟设：esMetric/esInverse/esFaraday 分量与规范化表在 esDomain R 上相等。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Generic/Tables.lean#L218-L223; SHA-256 0b8e01dc10c5b67eb7077e8a1630f890465fbae34c4775d6930d2f09bf7ef196. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
import Definitions.hex_f9.hex_33.Def_Atlas_EinsteinMaxwell_ES5_Generic_Data
import Definitions.hex_ef.hex_af.Def_Atlas_EinsteinMaxwell_ES5_Generic_Tables
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {R : Set ℝ} {B D A H W Φ Ψ : ℝ → ℝ}

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.bind_gi_0_0 (hE : ESData R B D A H W Φ Ψ) :
    Set.EqOn (esInverse B D A H W 0 0) (giG B D A H W 0 0) (esDomain R) := by sorry
