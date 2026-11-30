-- Prove2me | Theorems.hex_46.hex_38.Thm_ExactVacuumAtlas_EinsteinMaxwell_KN_F_3_2
-- name    : ExactVacuumAtlas.EinsteinMaxwell.KN.F_3_2
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-21T01:44:18.390503+00:00
-- url     : https://prove2.me/theorems/4638c7bc-4ce9-47b0-b514-cb3c261ea9fb
-- title:
--   KN field component F_{32} in rational atoms
-- statement:
--   KN field component F_{32} in rational atoms
--
--   Closed form of faradayKN a Q at index (3, 2) in the atoms Ui = 1/Σ etc., used by the generated KN tables.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN 场分量闭式（原子 Ui=1/Σ）。
-- source:
--   He Wang, Exact Spacetime Atlas IV: Certified Einstein–Maxwell Backgrounds and First Variations. Local source, no public repository; commit 543904bfcfa3bb169f43fc4d9dbd569999b71886; Atlas/EinsteinMaxwell/KN/Fields.lean#L143-L147; SHA-256 1703a0db2829e50b9c78470ea77810c26f1971c65857e810049e5f3924cca0bd. Registered definitions and literature: mission/PHYSICS_BOUNDARY.md (§H–§J); Müller–Grave arXiv:0904.4184; Newman et al., J. Math. Phys. 6 (1965) 918.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
open Real
open ExactVacuumAtlas
open scoped ContDiff
open ExactVacuumAtlas.Kerr.In (Ui Wi)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.KN
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (M a Q : ℝ)

theorem ExactVacuumAtlas.EinsteinMaxwell.KN.F_3_2 (x : Pt 4) : faradayKN a Q 3 2 x = ((-2:ℝ) * a^3 * Q) * (x 1) * sin (x 2) * cos (x 2) * Ui a (x 1) (x 2) ^ 2 + ((-2:ℝ) * a * Q) * (x 1) ^ 3 * sin (x 2) * cos (x 2) * Ui a (x 1) (x 2) ^ 2 := by sorry
