-- Prove2me | Theorems.hex_2c.hex_99.Thm_LateralTheory_E_LeafDescCut_goal_of
-- name    : LateralTheory.E.LeafDescCut.goal_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:17.056463+00:00
-- url     : https://prove2.me/theorems/2c992b68-5a20-5294-b39c-48935cb3a81c
-- title:
--   Leaf Desc Cut: goal of
-- statement:
--   The Leaf Desc Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean#L91-L109

import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
import Definitions.hex_33.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescCut
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_e3.hex_ba.Thm_LateralTheory_E_H1MultiplicativeGroup_goal_of
import Theorems.hex_55.hex_9e.Thm_LateralTheory_E_LeafKumCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H1MultiplicativeGroup
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescCut

theorem LateralTheory.E.LeafDescCut.goal_of (hH : LeafDescH) (hP : LeafDescP) : LateralTheory.E.H1MultiplicativeGroup.LeafDesc := by sorry
