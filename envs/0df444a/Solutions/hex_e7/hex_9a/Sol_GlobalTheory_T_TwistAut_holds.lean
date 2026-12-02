-- Prove2me | solution 1 for GlobalTheory.T.TwistAut_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:28:10.439067+00:00
-- url     : https://prove2.me/submissions/4a81ef1c-001f-4596-ab9a-b9b84e82a344

import Mathlib
import Definitions.hex_2b.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistAutHolds
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_7a.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistAutHoldsStatement
import Theorems.hex_3a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_TwistAutProof_twistAut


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
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.TwistAut := by
  first | exact @GlobalTheory.CompanionTheory.Ar.TwistAutProof.twistAut | exact GlobalTheory.CompanionTheory.Ar.TwistAutProof.twistAut | (intros; apply GlobalTheory.CompanionTheory.Ar.TwistAutProof.twistAut <;> assumption)
end _root_.GlobalTheory.T
