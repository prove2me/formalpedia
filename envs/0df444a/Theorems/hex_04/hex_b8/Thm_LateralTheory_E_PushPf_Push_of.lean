-- Prove2me | Theorems.hex_04.hex_b8.Thm_LateralTheory_E_PushPf_Push_of
-- name    : LateralTheory.E.PushPf.Push_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:50.937992+00:00
-- url     : https://prove2.me/theorems/04b86298-b652-5439-bad2-d01e451e0acd
-- title:
--   Push Pf: Push of
-- statement:
--   The Push Pf construction uses the Push of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushPf.lean#L84-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushPf.lean#L84-L114

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_f7.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_PushPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.PushPf
open LateralTheory.E.t_E3Cut TensorProduct

theorem LateralTheory.E.PushPf.Push_of : LateralTheory.E.AlgResPropsPf.Push := by sorry
