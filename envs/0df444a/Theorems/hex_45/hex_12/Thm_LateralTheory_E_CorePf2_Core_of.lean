-- Prove2me | Theorems.hex_45.hex_12.Thm_LateralTheory_E_CorePf2_Core_of
-- name    : LateralTheory.E.CorePf2.Core_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:12:20.111613+00:00
-- url     : https://prove2.me/theorems/4512be33-cdee-59f3-b4f0-59bb414750a7
-- title:
--   Core Pf2: Core of
-- statement:
--   The Core Pf2 construction uses the Core of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsClosedImmersionOfCover.lean#L50-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsClosedImmersionOfCover.lean#L50-L73

import Definitions.hex_7c.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_CorePf
import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Theorems.hex_01.hex_ff.Thm_LateralTheory_E_CorePf_Core_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.CorePf2

theorem LateralTheory.E.CorePf2.Core_of (hC : Covered) (hP : Piece) : LateralTheory.E.ChowGraphCut.Core := by sorry
