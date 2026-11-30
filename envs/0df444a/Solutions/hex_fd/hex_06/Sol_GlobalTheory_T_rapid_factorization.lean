-- Prove2me | solution 1 for GlobalTheory.T.rapid_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:05:18.859014+00:00
-- url     : https://prove2.me/submissions/50492935-a95f-4f82-a85a-c7a424357d2b

import Mathlib
import Definitions.hex_bb.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidFactorization
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_5f.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidFactorizationStatement
import Theorems.hex_f6.hex_b2.Thm_GlobalTheory_CompanionTheory_KerFc_factorRapid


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
theorem _root_.solution : GlobalTheory.CompanionTheory.KerFc.FactorRapid := by
  first | exact @GlobalTheory.CompanionTheory.KerFc.factorRapid | exact GlobalTheory.CompanionTheory.KerFc.factorRapid | (intros; apply GlobalTheory.CompanionTheory.KerFc.factorRapid <;> assumption)
end _root_.GlobalTheory.T
