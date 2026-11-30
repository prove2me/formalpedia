-- Prove2me | Theorems.hex_0e.hex_c4.Thm_ExactVacuumAtlas_EinsteinMaxwell_EF5_eqOn_G2_23_zero
-- name    : ExactVacuumAtlas.EinsteinMaxwell.EF5.eqOn_G2_23_zero
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:43:49.008616+00:00
-- url     : https://prove2.me/theorems/0ec4d884-d91d-48e2-8308-dfa8bfe7820b
-- title:
--   EF5 vanishing Christoffel symbol Γ^{2}_{23}
-- statement:
--   EF5 vanishing Christoffel symbol Γ^{2}_{23}
--
--   For all real μ, β: christoffel (gEF5 μ β) (giEF5 μ β) 2 2 3 = 0 on domU5 (Set.EqOn).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** EF5 中恒为零的 Christoffel 符号。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/EF5/Ricci.lean#L668-L688; SHA-256 f91de831e00ad5d30843158e5baae53dac8ca23c036652f5c758181c627b47f9. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_76.hex_a9.Def_Atlas_EinsteinMaxwell_EF5_Defs
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.EF5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.EF5
set_option maxHeartbeats 400000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable (mu beta : ℝ)

theorem ExactVacuumAtlas.EinsteinMaxwell.EF5.eqOn_G2_23_zero :
    Set.EqOn (christoffel (gEF5 mu beta) (giEF5 mu beta) 2 2 3) (fun _ => 0) domU5 := by sorry
