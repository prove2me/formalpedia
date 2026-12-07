-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgBaseCnt.md_pr_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:52.938989+00:00
-- url     : https://prove2.me/submissions/f7cf7bcc-bb8f-4229-9f3e-4feb4fd6e2a4

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
import Theorems.hex_a6.hex_be.Thm_GlobalTheory_CompanionTheory_RgBaseCnt_md_mul
import Theorems.hex_85.hex_d5.Thm_GlobalTheory_CompanionTheory_RgBaseCnt_md_pr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBaseCnt
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.RgBaseCnt
theorem _root_.solution (t : Fˣ) (a : (AF F)ˣ) : md (pr t * a) = md a := by
  rw [md_mul, md_pr, one_mul]
end GlobalTheory.CompanionTheory.RgBaseCnt
