-- Prove2me | Theorems.hex_1f.hex_62.Thm_LateralTheory_DivDb_SpecLiePf_SpecLie_of
-- name    : LateralTheory.DivDb.SpecLiePf.SpecLie_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:51.588983+00:00
-- url     : https://prove2.me/theorems/1f6215a0-c4e1-533a-8a07-8d5b07ac3803
-- title:
--   Spec Lie Pf: Spec Lie of
-- statement:
--   The Spec Lie Pf construction uses the Spec Lie of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SpecLiePf.lean#L7-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SpecLiePf.lean#L7-L64

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_70.hex_ae.Def_Development_EtaleCohomology_DivisorCycles_SpecLiePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.SpecLiePf
open LateralTheory.DivDb

theorem LateralTheory.DivDb.SpecLiePf.SpecLie_of (hS : SpecPt) : SpecLie := by sorry
