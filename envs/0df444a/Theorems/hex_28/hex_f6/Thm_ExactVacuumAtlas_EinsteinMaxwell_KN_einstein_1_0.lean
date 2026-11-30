-- Prove2me | Theorems.hex_28.hex_f6.Thm_ExactVacuumAtlas_EinsteinMaxwell_KN_einstein_1_0
-- name    : ExactVacuumAtlas.EinsteinMaxwell.KN.einstein_1_0
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-21T01:47:41.322773+00:00
-- url     : https://prove2.me/theorems/28f6de04-a973-4183-b5a6-639650d62e47
-- title:
--   KN Einstein residual E_{10} = 0
-- statement:
--   KN Einstein residual E_{10} = 0
--
--   einsteinMaxwell (gKN) (giKN) (faradayKN) 1 0 = 0 on domReg.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN Einstein 残差分量为零。
-- source:
--   He Wang, Exact Spacetime Atlas IV: Certified Einstein–Maxwell Backgrounds and First Variations. Local source, no public repository; commit 543904bfcfa3bb169f43fc4d9dbd569999b71886; Atlas/EinsteinMaxwell/KN/Einstein.lean#L60-L64; SHA-256 63a254f176601e5da05dba1f10f10a220b1f1056f8d0aa253e2664d1d7518a5e. Registered definitions and literature: mission/PHYSICS_BOUNDARY.md (§H–§J); Müller–Grave arXiv:0904.4184; Newman et al., J. Math. Phys. 6 (1965) 918.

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

theorem ExactVacuumAtlas.EinsteinMaxwell.KN.einstein_1_0 (x : Pt 4) (hx : x ∈ domReg M a Q) :
    einsteinMaxwell (gKN M a Q) (giKN M a Q) (faradayKN a Q) 1 0 x = 0 := by sorry
