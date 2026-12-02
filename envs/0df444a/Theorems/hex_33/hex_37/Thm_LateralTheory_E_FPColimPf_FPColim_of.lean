-- Prove2me | Theorems.hex_33.hex_37.Thm_LateralTheory_E_FPColimPf_FPColim_of
-- name    : LateralTheory.E.FPColimPf.FPColim_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:27.885157+00:00
-- url     : https://prove2.me/theorems/3337d0c3-b1ac-5071-a2c6-6c37fc4d4179
-- title:
--   FPColim Pf: FPColim of
-- statement:
--   The FPColim Pf construction uses the FPColim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L211-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L211-L214

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable

theorem LateralTheory.E.FPColimPf.FPColim_of : FPColim := by sorry
