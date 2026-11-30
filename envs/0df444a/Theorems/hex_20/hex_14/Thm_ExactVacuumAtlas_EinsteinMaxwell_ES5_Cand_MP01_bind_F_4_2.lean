-- Prove2me | Theorems.hex_20.hex_14.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_MP01_bind_F_4_2
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.bind_F_4_2
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:49:22.519021+00:00
-- url     : https://prove2.me/theorems/2014c3e9-058d-45f0-9795-b016bd541d60
-- title:
--   MP01 (μ = 3, a = 1/2): binding of F component (4, 2)
-- statement:
--   MP01 (μ = 3, a = 1/2): binding of F component (4, 2)
--
--   For candidate MP01 (μ = 3, a = 1/2): the transcribed candidate component (candG / candGi / candF, according to F) (4, 2) equals the normalised closed form (gN / giN / FN) on dom (Set.EqOn).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选数据分量与规范化闭式在 dom 上相等。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/MP01/EM.lean#L313-L318; SHA-256 455a652cff7eba5d84e372851b49f3195a5f296c8a464a2f2a34d04d1a5c84bb. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_0c.hex_69.Def_Atlas_EinsteinMaxwell_ES5_Cand_MP01_Defs
import Definitions.hex_35.hex_a6.Def_Atlas_EinsteinMaxwell_ES5_Cand_MP01_EM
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

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.bind_F_4_2 : Set.EqOn (candF 4 2) (FN 4 2) dom := by sorry
