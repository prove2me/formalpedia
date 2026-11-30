-- Prove2me | Theorems.hex_45.hex_ca.Thm_LateralTheory_E_PartDiagCut_goal_of
-- name    : LateralTheory.E.PartDiagCut.goal_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:17:18.232448+00:00
-- url     : https://prove2.me/theorems/45cafa87-13cf-5981-bbc4-87d674298202
-- title:
--   Part Diag Cut: goal of
-- statement:
--   The Part Diag Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDiagCut.lean#L106-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDiagCut.lean#L106-L120

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Theorems.hex_f1.hex_4c.Thm_LateralTheory_E_HensCut_goal_of
import Theorems.hex_65.hex_de.Thm_LateralTheory_E_QuotAcycCut_goal_of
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
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PartDiagCut
variable {B : Type} [CommRing B]

theorem LateralTheory.E.PartDiagCut.goal_of (hdir : PartDirected) (hid : DiagId) (hcomp : DiagComp) (hnat : DiagNat) (hprod : StageProd)
    (ha : PartA) (hb : PartB) (hc : PartC) : LateralTheory.E.HensCut.PartDiag := by sorry
