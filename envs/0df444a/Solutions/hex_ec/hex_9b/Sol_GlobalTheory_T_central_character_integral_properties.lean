-- Prove2me | solution 1 for GlobalTheory.T.central_character_integral_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:23.944671+00:00
-- url     : https://prove2.me/submissions/14e4d082-4dbc-4ec6-b688-6450f356a624

import Mathlib
import Definitions.hex_e1.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterIntegralProperties
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterIntegralPropertiesStatement
import Theorems.hex_47.hex_c3.Thm_GlobalTheory_CompanionTheory_FundamentalDomainCentralCharacter_fundamental_domain_integral_central_vanishing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.R.G1a → Ad3.R.G1 := by
  first | exact @GlobalTheory.CompanionTheory.FundamentalDomainCentralCharacter.fundamental_domain_integral_central_vanishing | exact GlobalTheory.CompanionTheory.FundamentalDomainCentralCharacter.fundamental_domain_integral_central_vanishing | (intros; apply GlobalTheory.CompanionTheory.FundamentalDomainCentralCharacter.fundamental_domain_integral_central_vanishing <;> assumption)
end _root_.GlobalTheory.T
