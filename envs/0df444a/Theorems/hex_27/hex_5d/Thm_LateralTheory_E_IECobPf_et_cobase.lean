-- Prove2me | Theorems.hex_27.hex_5d.Thm_LateralTheory_E_IECobPf_et_cobase
-- name    : LateralTheory.E.IECobPf.et_cobase
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:48:38.043382+00:00
-- url     : https://prove2.me/theorems/275db53e-4334-54f1-8c59-3feb8ec16b9a
-- title:
--   IECob Pf: et cobase
-- statement:
--   The IECob Pf construction uses the et cobase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECobPf.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECobPf.lean#L7-L8

import Definitions.hex_b6.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks
import Definitions.hex_42.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_IECobPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.IECobPf

theorem LateralTheory.E.IECobPf.et_cobase : Et.IsStableUnderCobaseChange := by sorry
