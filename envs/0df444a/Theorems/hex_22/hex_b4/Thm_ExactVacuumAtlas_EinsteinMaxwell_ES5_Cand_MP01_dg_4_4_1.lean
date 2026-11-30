-- Prove2me | Theorems.hex_22.hex_b4.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_MP01_dg_4_4_1
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.dg_4_4_1
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:50:58.809527+00:00
-- url     : https://prove2.me/theorems/22b478f0-1b5a-4cdf-9605-2d54b59c4911
-- title:
--   MP01 (μ = 3, a = 1/2): metric derivative ∂_1 g_{44}
-- statement:
--   MP01 (μ = 3, a = 1/2): metric derivative ∂_1 g_{44}
--
--   Generated table lemma for candidate MP01 (μ = 3, a = 1/2): pd 1 (gN 4 4) x equals the expression printed in the statement for every x ∈ dom.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选度规表项的坐标导数。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/MP01/Chr.lean#L357-L361; SHA-256 579852ad501dc5fb127d39ea1568832e6df93c261cf0e4bd33e2fe75f3430707. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_0c.hex_69.Def_Atlas_EinsteinMaxwell_ES5_Cand_MP01_Defs
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.dg_4_4_1 (x : Pt 5) (hx : x ∈ dom) :
    pd 1 (gN 4 4) x = ((-32:ℝ) * x 1 ^ 5 * x 2 + (32:ℝ) * x 1 ^ 5 + (-16:ℝ) * x 1 ^ 3 * x 2 + (16:ℝ) * x 1 ^ 3 + (-24:ℝ) * x 1 * x 2 ^ 2 + (46:ℝ) * x 1 * x 2 + (-22:ℝ) * x 1) / ((1:ℝ) * fS (x 1) ^ 2) := by sorry
