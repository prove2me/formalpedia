-- Prove2me | Theorems.hex_09.hex_e8.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_ricci_3_3
-- name    : ExactVacuumAtlas.EinsteinMaxwell.RN.EF.ricci_3_3
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-21T01:48:55.942457+00:00
-- url     : https://prove2.me/theorems/09e86df0-b6ff-4a5b-b6ab-638994ea4c24
-- title:
--   RN EF Ricci component R_{33}
-- statement:
--   RN EF Ricci component R_{33}
--
--   Closed form of ricciOf (gRN M b) (giRN M b) at (3, 3) on domRN, for every real b.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** RN EF Ricci 分量闭式（任意 b）。
-- source:
--   He Wang, Exact Spacetime Atlas IV: Certified Einstein–Maxwell Backgrounds and First Variations. Local source, no public repository; commit 543904bfcfa3bb169f43fc4d9dbd569999b71886; Atlas/EinsteinMaxwell/RN/EFTables.lean#L1676-L1682; SHA-256 357665b31cd7a1216ed99e3ed471e28bd4f147930744b8837a0c9f3507a75f0c. Registered definitions and literature: mission/PHYSICS_BOUNDARY.md (§H–§J); Müller–Grave arXiv:0904.4184; Newman et al., J. Math. Phys. 6 (1965) 918.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_ca.hex_1e.Def_Atlas_EinsteinMaxwell_RN_Defs
open Real
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.RN
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.RN
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (M b : ℝ)

theorem ExactVacuumAtlas.EinsteinMaxwell.RN.EF.ricci_3_3 (x : Pt 4) (hx : x ∈ domRN)   :
    ricciOf (gRN M b) (giRN M b) 3 3 x = b * sin (x 2)^2 / (x 1)^2 := by sorry
