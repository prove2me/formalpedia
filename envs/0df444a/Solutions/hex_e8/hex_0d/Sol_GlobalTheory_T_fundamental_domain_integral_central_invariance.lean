-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_integral_central_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:30.617355+00:00
-- url     : https://prove2.me/submissions/88df2ebf-65c6-4763-afe2-e0115b6af087

import Mathlib
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvarianceStatement
import Theorems.hex_63.hex_4e.Thm_GlobalTheory_CompanionTheory_RS_rankinSelberg_measure_facts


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
theorem _root_.solution : Ad3.R.G1a := by
  first | exact @GlobalTheory.CompanionTheory.RS.rankinSelberg_measure_facts | exact GlobalTheory.CompanionTheory.RS.rankinSelberg_measure_facts | (intros; apply GlobalTheory.CompanionTheory.RS.rankinSelberg_measure_facts <;> assumption)
end _root_.GlobalTheory.T
