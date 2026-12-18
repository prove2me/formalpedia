-- Prove2me | solution 1 for GlobalTheory.T.matching_transfer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:34:41.60067+00:00
-- url     : https://prove2.me/submissions/418393dc-3e05-45ce-97b6-9cc17cc1902f

import Mathlib
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_ae.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOfStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_bf.hex_64.Thm_GlobalTheory_CompanionTheory_MatchPow_matchTOf
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : MatchTOf := by
  first | exact @GlobalTheory.CompanionTheory.MatchPow.matchTOf | exact GlobalTheory.CompanionTheory.MatchPow.matchTOf | (intros; apply GlobalTheory.CompanionTheory.MatchPow.matchTOf <;> assumption)
end _root_.GlobalTheory.T
