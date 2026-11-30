-- Prove2me | Theorems.hex_17.hex_41.Thm_LateralTheory_E_ColimHensPf_ColimHens_of
-- name    : LateralTheory.E.ColimHensPf.ColimHens_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:04.980789+00:00
-- url     : https://prove2.me/theorems/1741c6dd-97a8-531d-837c-f6708dab14a7
-- title:
--   Colim Hens Pf: Colim Hens of
-- statement:
--   The Colim Hens Pf construction uses the Colim Hens of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L135-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean#L135-L218

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.ColimHensPf
open LateralTheory.E.ColimHensPf

theorem LateralTheory.E.ColimHensPf.ColimHens_of : LateralTheory.E.HensCut.ColimHens := by sorry
