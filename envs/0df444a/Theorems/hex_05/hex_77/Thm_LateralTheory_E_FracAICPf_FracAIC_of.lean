-- Prove2me | Theorems.hex_05.hex_77.Thm_LateralTheory_E_FracAICPf_FracAIC_of
-- name    : LateralTheory.E.FracAICPf.FracAIC_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:48:59.857042+00:00
-- url     : https://prove2.me/theorems/057737e6-6054-4670-9cb1-b44c80ed0427
-- title:
--   Frac AICPf: Frac AIC of
-- statement:
--   The Frac AICPf construction uses the Frac AIC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FracAICPf.lean#L8-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FracAICPf.lean#L8-L41

import Definitions.hex_b6.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks
import Definitions.hex_27.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_FracAICPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.FracAICPf
open Classical

theorem LateralTheory.E.FracAICPf.FracAIC_of : LateralTheory.E.ULAStalkPf.FracAIC := by sorry
