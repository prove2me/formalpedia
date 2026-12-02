-- Prove2me | Theorems.hex_34.hex_89.Thm_LateralTheory_E_UnderFAPf_UnderFA_of
-- name    : LateralTheory.E.UnderFAPf.UnderFA_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:32.245102+00:00
-- url     : https://prove2.me/theorems/3489a919-3f6c-5d14-8647-20e138626616
-- title:
--   Under FAPf: Under FA of
-- statement:
--   The Under FAPf construction uses the Under FA of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnderFAOf.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnderFAOf.lean#L33-L42

import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
import Definitions.hex_4a.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_UnderFAOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Cardinal
open LateralTheory LateralTheory.E LateralTheory.E.UnderFAPf
attribute [local instance] fact_isRegular_aleph0

theorem LateralTheory.E.UnderFAPf.UnderFA_of (hC : FPColim) : LateralTheory.E.IECompPf.UnderFA := by sorry
