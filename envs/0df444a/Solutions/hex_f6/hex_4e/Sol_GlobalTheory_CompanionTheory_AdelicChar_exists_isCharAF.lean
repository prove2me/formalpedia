-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicChar.exists_isCharAF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:48:51.479902+00:00
-- url     : https://prove2.me/submissions/e76b7009-9509-40d3-8f9f-1f381f2657d6

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_04.hex_78.Def_Formalism_UnipotentAdelicQuotients_StdAdditiveCharExists
import Definitions.hex_90.hex_ef.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_BridgeStdAddChar
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_ExistsIsCharAFOfStd
import Theorems.hex_2c.hex_4d.Thm_GlobalTheory_CompanionTheory_AdelicChar_exists_isCharAF_of_std
import Theorems.hex_f4.hex_8d.Thm_PI_Bridge_bridge_stdAddChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicChar
namespace GlobalTheory.CompanionTheory.AdelicChar
theorem _root_.solution (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyReal F) :
    ∃ ψ, IsCharAF F ψ :=
  exists_isCharAF_of_std PI.Bridge.bridge_stdAddChar F hF
end GlobalTheory.CompanionTheory.AdelicChar
