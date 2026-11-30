-- Prove2me | Theorems.hex_37.hex_c1.Thm_LateralTheory_E_CoverIntegralClosure_aic_integralClosure
-- name    : LateralTheory.E.CoverIntegralClosure.aic_integralClosure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:25.104902+00:00
-- url     : https://prove2.me/theorems/37c1cecb-2f06-56bd-bdc1-e67eb7c54835
-- title:
--   Cover Integral Closure: aic integral Closure
-- statement:
--   The Cover Integral Closure construction uses the aic integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverIntegralClosure.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CoverIntegralClosure.lean#L12-L30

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

theorem LateralTheory.E.CoverIntegralClosure.aic_integralClosure (P : Type) [CommRing P] [IsDomain P] :
    AIC (integralClosure P (AlgebraicClosure (FractionRing P))) := by sorry
