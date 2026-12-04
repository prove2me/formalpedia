-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinLevelTw.thP_thP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:36:22.617244+00:00
-- url     : https://prove2.me/submissions/08b06d78-f77a-4d8f-aed5-419a44f85750

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_10.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLevelFacts
import Theorems.hex_25.hex_75.Thm_GlobalTheory_EulerTwU_thF_thF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinLevelTw
open PositivityTheory.Rg.BcB.G8
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.FinLevelTw
theorem _root_.solution (y : Gf E a b) : thP E a b (thP E a b y) = y :=
  Prod.ext (GlobalTheory.EulerTwU.thF_thF y.1) (GlobalTheory.EulerTwU.thF_thF y.2)
end GlobalTheory.CompanionTheory.FinLevelTw
