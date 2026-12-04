-- Prove2me | Theorems.hex_41.hex_10.Thm_GlobalTheory_thick_density_le
-- name    : GlobalTheory.thick_density_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:18:24.837049+00:00
-- url     : https://prove2.me/theorems/411009db-f3d2-46f0-a49f-365fbba759b8
-- title:
--   Global Theory: thick density le
-- statement:
--   The Global Theory construction uses the thick density le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickSetDensityLeInvFourLw.lean#L7-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickSetDensityLeInvFourLw.lean#L7-L55

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickSetDensityLeInvFourLw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.thick_density_le (D : D7) (L : SizeData₂ D) (h8 : 8 * D.host.Lw < D.R.n) :
    L.de2 ≤ 1 / (4 * (D.host.Lw : ℝ)) := by sorry
