-- Prove2me | solution 1 for GlobalTheory.T.generator_pow_split_places_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:55:23.964763+00:00
-- url     : https://prove2.me/submissions/f036acdf-184c-46f1-b792-6ed0ba5b6273

import Mathlib
import Definitions.hex_9e.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratorPowSplitPlacesIdempotent
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_c5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratorPowSplitPlacesIdempotentStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_db.hex_c3.Thm_GlobalTheory_CompanionTheory_SplitPlacePowers_generator_pow_split_places_of_idempotent
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution : PositivityTheory.Rg.BcB.F.MLM.SplitPowersOfIdempotents := by
  first | exact @GlobalTheory.CompanionTheory.SplitPlacePowers.generator_pow_split_places_of_idempotent | exact GlobalTheory.CompanionTheory.SplitPlacePowers.generator_pow_split_places_of_idempotent | (intros; apply GlobalTheory.CompanionTheory.SplitPlacePowers.generator_pow_split_places_of_idempotent <;> assumption)
end _root_.GlobalTheory.T
