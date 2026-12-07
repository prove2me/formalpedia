-- Prove2me | solution 1 for GlobalTheory.T.hermitian_covolume_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:10.088495+00:00
-- url     : https://prove2.me/submissions/4d76fcf0-447d-43ed-abe3-829597df9af6

import Mathlib
import Definitions.hex_13.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCovolumeFormula
import Definitions.hex_06.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_MeasProps
import Definitions.hex_7f.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCovolumeFormulaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ad.hex_e1.Thm_GlobalTheory_CompanionTheory_SW_HermCov_hermCovol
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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.KWhit.MeasP.HermCovol := by
  first | exact @GlobalTheory.CompanionTheory.SW.HermCov.hermCovol | exact GlobalTheory.CompanionTheory.SW.HermCov.hermCovol | (intros; apply GlobalTheory.CompanionTheory.SW.HermCov.hermCovol <;> assumption)
end _root_.GlobalTheory.T
