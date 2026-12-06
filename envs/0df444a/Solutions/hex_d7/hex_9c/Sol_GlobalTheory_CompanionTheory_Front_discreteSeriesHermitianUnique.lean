-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Front.discreteSeriesHermitianUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:41.070587+00:00
-- url     : https://prove2.me/submissions/9a2b4a5e-0740-45c8-8e44-bc73f8e3cc11

import Mathlib
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_bc.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DiscreteSeriesUpqUnique
import Definitions.hex_d9.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DiscreteSeriesHermitianUnique
import Theorems.hex_5c.hex_ac.Thm_GlobalTheory_CompanionTheory_Front_discreteSeriesUpqUnique
import Theorems.hex_a4.hex_c8.Thm_GlobalTheory_Published_discreteSeriesHermitianUnique_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Front
namespace GlobalTheory.CompanionTheory.Front
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesHermitianUnique :=
  GlobalTheory.Published.discreteSeriesHermitianUnique_iff.2 discreteSeriesUpqUnique
end GlobalTheory.CompanionTheory.Front
