-- Prove2me | solution 1 for GlobalTheory.T.strict_fundamentalSet_integralStabilizer_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:02.609512+00:00
-- url     : https://prove2.me/submissions/f9c17ed6-cca6-4c33-accc-5775e484d891

import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetIntegralStabilizerExists
import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_09.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetIntegralStabilizerExistsStatement
import Theorems.hex_e8.hex_60.Thm_GlobalTheory_TypeAsm_fundC_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.TypeAsm.FundC := by
  first | exact @GlobalTheory.TypeAsm.fundC_holds | exact GlobalTheory.TypeAsm.fundC_holds | (intros; apply GlobalTheory.TypeAsm.fundC_holds <;> assumption)
