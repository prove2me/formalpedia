-- Prove2me | Theorems.hex_1c.hex_65.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Generic_ric_4_4
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.ric_4_4
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T14:04:08.04257+00:00
-- url     : https://prove2.me/theorems/1c650abb-97f6-43fe-b848-60f1da82a994
-- title:
--   Generic Ricci table entry R_{44}
-- statement:
--   Generic Ricci table entry R_{44}
--
--   Under ESData R B D A H W Φ Ψ, for x ∈ esDomain R: ricciOf (gG …) (giG …) 4 4 x equals the expression in the radial jets printed in the statement.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 一般拟设的 Ricci 表项（ESData 下）。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Generic/Ricci.lean#L140-L144; SHA-256 7203582e7bfdf8887d7272cf22e1ffcb8b050397b9ee47d4ed910e7603b4214c. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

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

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Generic.ric_4_4 (hE : ESData R B D A H W Φ Ψ) (x : Pt 5) (hx : x ∈ (esDomain R)) :
    ricciOf (gG B D A H W) (giG B D A H W) 4 4 x = ((-16:ℝ) * B (x 1) * D (x 1) ^ 2 * A (x 1) ^ 2 * H (x 1) * x 2 ^ 2 + (16:ℝ) * B (x 1) * D (x 1) ^ 2 * A (x 1) ^ 2 * H (x 1) * x 2 + (8:ℝ) * B (x 1) * D (x 1) ^ 2 * A (x 1) * H (x 1) ^ 2 * x 2 ^ 2 + (-8:ℝ) * B (x 1) * D (x 1) ^ 2 * A (x 1) * H (x 1) ^ 2 * x 2 + (8:ℝ) * B (x 1) * D (x 1) ^ 2 * H (x 1) ^ 3 * x 2 ^ 2 + (-16:ℝ) * B (x 1) * D (x 1) ^ 2 * H (x 1) ^ 3 * x 2 + (8:ℝ) * B (x 1) * D (x 1) ^ 2 * H (x 1) ^ 3 + (1:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv A (x 1) * deriv H (x 1) * x 2 ^ 2 + (-1:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv A (x 1) * deriv H (x 1) * x 2 + (2:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv (deriv A) (x 1) * H (x 1) * x 2 ^ 2 + (-2:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv (deriv A) (x 1) * H (x 1) * x 2 + (-2:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv (deriv H) (x 1) * x 2 ^ 2 + (4:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv (deriv H) (x 1) * x 2 + (-2:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv (deriv H) (x 1) + (1:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv H (x 1) ^ 2 * x 2 ^ 2 + (-2:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv H (x 1) ^ 2 * x 2 + (1:ℝ) * B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv H (x 1) ^ 2 + (-2:ℝ) * B (x 1) * D (x 1) * A (x 1) * deriv A (x 1) * H (x 1) * deriv H (x 1) * x 2 ^ 2 + (4:ℝ) * B (x 1) * D (x 1) * A (x 1) * deriv A (x 1) * H (x 1) * deriv H (x 1) * x 2 + (-2:ℝ) * B (x 1) * D (x 1) * A (x 1) * deriv A (x 1) * H (x 1) * deriv H (x 1) + (-1:ℝ) * B (x 1) * deriv D (x 1) * A (x 1) ^ 2 * deriv A (x 1) * H (x 1) * x 2 ^ 2 + (1:ℝ) * B (x 1) * deriv D (x 1) * A (x 1) ^ 2 * deriv A (x 1) * H (x 1) * x 2 + (1:ℝ) * B (x 1) * deriv D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv H (x 1) * x 2 ^ 2 + (-2:ℝ) * B (x 1) * deriv D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv H (x 1) * x 2 + (1:ℝ) * B (x 1) * deriv D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv H (x 1) + (1:ℝ) * deriv B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv A (x 1) * H (x 1) * x 2 ^ 2 + (-1:ℝ) * deriv B (x 1) * D (x 1) * A (x 1) ^ 2 * deriv A (x 1) * H (x 1) * x 2 + (-1:ℝ) * deriv B (x 1) * D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv H (x 1) * x 2 ^ 2 + (2:ℝ) * deriv B (x 1) * D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv H (x 1) * x 2 + (-1:ℝ) * deriv B (x 1) * D (x 1) * A (x 1) ^ 2 * H (x 1) * deriv H (x 1) + (-2:ℝ) * D (x 1) * A (x 1) ^ 2 * H (x 1) ^ 3 * deriv W (x 1) ^ 2 * x 2 ^ 2 + (4:ℝ) * D (x 1) * A (x 1) ^ 2 * H (x 1) ^ 3 * deriv W (x 1) ^ 2 * x 2 + (-2:ℝ) * D (x 1) * A (x 1) ^ 2 * H (x 1) ^ 3 * deriv W (x 1) ^ 2) / ((4:ℝ) * B (x 1) * D (x 1) ^ 2 * A (x 1) ^ 2 * H (x 1)) := by sorry
