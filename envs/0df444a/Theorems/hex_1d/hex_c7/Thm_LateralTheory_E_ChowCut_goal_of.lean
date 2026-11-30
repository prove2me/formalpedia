-- Prove2me | Theorems.hex_1d.hex_c7.Thm_LateralTheory_E_ChowCut_goal_of
-- name    : LateralTheory.E.ChowCut.goal_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:12:10.200479+00:00
-- url     : https://prove2.me/theorems/1dc7de26-217c-4c04-8a5d-fc5459ed0511
-- title:
--   Chow Cut: goal of
-- statement:
--   The Chow Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChowCut.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChowCut.lean#L20-L39

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_63.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_ChowCut
import Theorems.hex_86.hex_ad.Thm_LateralTheory_E_t_E2Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.ChowCut

theorem LateralTheory.E.ChowCut.goal_of (hI : Img) (hC : ChowL) (hN : Norm) : LateralTheory.E.t_E2Cut.Chow := by sorry
