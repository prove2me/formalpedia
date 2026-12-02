-- Prove2me | Theorems.hex_1d.hex_5f.Thm_LateralTheory_E_SpreadPf_Spread_of
-- name    : LateralTheory.E.SpreadPf.Spread_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:30.070148+00:00
-- url     : https://prove2.me/theorems/1d5fad2d-6a97-54fb-98e5-257b049798dd
-- title:
--   Spread Pf: Spread of
-- statement:
--   The Spread Pf construction uses the Spread of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/EtSpreads.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/EtSpreads.lean#L10-L17

import Definitions.hex_44.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_DescendPf
import Definitions.hex_48.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf

theorem LateralTheory.E.SpreadPf.Spread_of (hE : EtSpreads) : LateralTheory.E.DescendPf.Spread := by sorry
