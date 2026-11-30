-- Prove2me | Theorems.hex_2e.hex_63.Thm_LateralTheory_DivDb_TangentDegree_TanDeg_of
-- name    : LateralTheory.DivDb.TangentDegree.TanDeg_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:48:57.50726+00:00
-- url     : https://prove2.me/theorems/2e636361-6459-58af-a8e2-6bf07e1b23e3
-- title:
--   Tangent Degree: Tan Deg of
-- statement:
--   The Tangent Degree construction uses the Tan Deg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentDegree.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentDegree.lean#L102-L108

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentDegree
open LateralTheory.DivDb
variable {C : Type} [Field C]

theorem LateralTheory.DivDb.TangentDegree.TanDeg_of (hE : ExpVan) (hD : DegPoly) : TanDeg := by sorry
