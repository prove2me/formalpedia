-- Prove2me | solution 1 for GlobalTheory.dixmierMalliavinFactorisation_fromLibrary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:19:52.074312+00:00
-- url     : https://prove2.me/submissions/d0d9a2af-94dc-4a9b-bc27-bb561a658d0e

import Mathlib
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_cb.hex_fb.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_DixmierMalliavin_DixmierMalliavinFactorisationHolds
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DixmierMalliavinFactorisationFromLibrary
import Theorems.hex_f7.hex_e4.Thm_CompanionTheory_DM_dixmierMalliavinFactorisation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.DixmierMalliavinFactorisation :=
  CompanionTheory.DM.dixmierMalliavinFactorisation_holds
end GlobalTheory
