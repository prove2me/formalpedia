-- Prove2me | solution 1 for GlobalTheory.T.natInvIso_of_localTateDuality_cyclotomicTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:16.905928+00:00
-- url     : https://prove2.me/submissions/2375c6ad-2b8f-499e-a9af-8606f74d4906

import Mathlib
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatInvIsoOfLocalTateDualityCyclotomicTwist
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_b9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatInvIsoOfLocalTateDualityCyclotomicTwistStatement
import Theorems.hex_bf.hex_fb.Thm_GlobalTheory_natInvIso_of_localTateDuality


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
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ReciprocityTheory.ChartRestriction.T2.NatInvIso := by
  first | exact @GlobalTheory.natInvIso_of_localTateDuality | exact GlobalTheory.natInvIso_of_localTateDuality | (intros; apply GlobalTheory.natInvIso_of_localTateDuality <;> assumption)
end _root_.GlobalTheory.T
