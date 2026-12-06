-- Prove2me | solution 2 for GlobalTheory.T.dilateLaw_pointKernel_of_coefficientKernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:07.953907+00:00
-- url     : https://prove2.me/submissions/a93b7de8-ff16-4355-9084-426713dbe309

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DilateLawPointKernelOfCoefficientKernel
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DilateLawPointKernelOfCoefficientKernelStatement
import Theorems.hex_11.hex_9b.Thm_GlobalTheory_LvT_Built_DilPass_dilLaw_of_kerDil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (B : Built.Dat D u) (i : ℕ) (sp : Split (B.J.A i) B.J.T) (sp' : Split (B.J.A (i + 1)) B.J.T) (M : PtModel B.ch i) (M' : PtModel B.ch (i + 1)) (R : B.Real i sp M) (R' : B.Real (i + 1) sp' M') (k : B.Ker i) (K : KerPt M M'), K.TgtEq → Built.Dat.KerIs R R' K k → Built.Dat.KerDil k → K.DilLaw := by
  first | exact @GlobalTheory.LvT.Built.DilPass.dilLaw_of_kerDil | exact GlobalTheory.LvT.Built.DilPass.dilLaw_of_kerDil | (intros; apply GlobalTheory.LvT.Built.DilPass.dilLaw_of_kerDil <;> assumption)
end _root_.GlobalTheory.T
