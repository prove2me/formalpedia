-- Prove2me | Theorems.hex_01.hex_e1.Thm_LateralTheory_EWeil_LerayCut_goal_of
-- name    : LateralTheory.EWeil.LerayCut.goal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:39:11.219198+00:00
-- url     : https://prove2.me/theorems/01e1cbb9-9002-5c29-9ad9-960ebf7f6436
-- title:
--   Leray Cut: goal of
-- statement:
--   The Leray Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/LerayCut.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/LerayCut.lean#L50-L66

import Definitions.hex_4a.hex_78.Def_Development_EtaleCohomology_WeilConjectures_ArtinCut
import Definitions.hex_05.hex_b1.Def_Development_EtaleCohomology_WeilConjectures_LerayCut
import Theorems.hex_02.hex_cd.Thm_LateralTheory_EWeil_ArtinCut_goal_of
import Theorems.hex_cf.hex_22.Thm_LateralTheory_E_t_E3Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.t_E3Cut (Et IE SHExists IEComp pC)
open LateralTheory.EWeil.ArtinCut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.LerayCut
universe u v w

theorem LateralTheory.EWeil.LerayCut.goal_of (hH : Hyper.{2, 1, 1}) (hZ : ZeroSheaf) (hP : Push) : LateralTheory.EWeil.ArtinCut.Leray := by sorry
