-- Prove2me | Theorems.hex_24.hex_14.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Generic_em_red_4_4
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.em_red_4_4
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T14:04:36.451271+00:00
-- url     : https://prove2.me/theorems/24149639-4251-4333-996f-8cba6557e3a6
-- title:
--   Residual component E_{44} through the reduced functions
-- statement:
--   Residual component E_{44} through the reduced functions
--
--   Under ESData, for x ∈ esDomain R: einsteinMaxwellD (esMetric …) (esInverse …) (esFaraday …) 4 4 x equals the combination of redE_tt, redE_tσ, redE_rr, redE_uu, redE_σσ at r = x 1 printed in the statement.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 残差分量 E_ab 用五个约化函数表示。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Generic/Reduced.lean#L401-L406; SHA-256 9b826fa37b3eb742414809da83be125f760708c6b7efb905716682ad3dda2820. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
import Definitions.hex_f9.hex_33.Def_Atlas_EinsteinMaxwell_ES5_Generic_Data
import Definitions.hex_80.hex_79.Def_Atlas_EinsteinMaxwell_ES5_Generic_Reduced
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

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.em_red_4_4 (hE : ESData R B D A H W Φ Ψ) (x : Pt 5) (hx : x ∈ (esDomain R)) :
    einsteinMaxwellD (esMetric B D A H W) (esInverse B D A H W) (esFaraday Φ Ψ) 4 4 x = ((-1:ℝ) * A (x 1) * x 2 ^ 2 + (1:ℝ) * A (x 1) * x 2) * redE_uu B D A H W Φ Ψ (x 1) + ((1:ℝ) * H (x 1) * x 2 ^ 2 + (-2:ℝ) * H (x 1) * x 2 + (1:ℝ) * H (x 1)) * redE_σσ B D A H W Φ Ψ (x 1) := by sorry
