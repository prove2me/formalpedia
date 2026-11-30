-- Prove2me | Theorems.hex_09.hex_4f.Thm_LateralTheory_E_CoverIntegralClosure_Cover_of
-- name    : LateralTheory.E.CoverIntegralClosure.Cover_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:24.902772+00:00
-- url     : https://prove2.me/theorems/094fc6b4-bde5-51ea-b406-29de0737b6c5
-- title:
--   Cover Integral Closure: Cover of
-- statement:
--   The Cover Integral Closure construction uses the Cover of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverIntegralClosure.lean#L41-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverIntegralClosure.lean#L41-L80

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_27.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_CoverIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CoverIntegralClosure

theorem LateralTheory.E.CoverIntegralClosure.Cover_of : LateralTheory.E.t_E1Cut.Cover := by sorry
