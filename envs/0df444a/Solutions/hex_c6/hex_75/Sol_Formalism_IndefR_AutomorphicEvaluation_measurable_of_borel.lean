-- Prove2me | solution 1 for Formalism.IndefR.AutomorphicEvaluation.measurable_of_borel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:14.508601+00:00
-- url     : https://prove2.me/submissions/07efb4b9-cf80-4c78-ba14-08b69c8f8a09

import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Theorems.hex_62.hex_fa.Thm_Formalism_IndefR_PeterssonHilbertSpace_borel_GA
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta Formalism.L2.SG.RowDict
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.AutomorphicEvaluation
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (ι : GA D (D.sp.Y 0) ≃ₜ* X.B.I.GA)
    (hB : BorelSpace X.B.I.GA) :
    Measurable (ι.toMulEquiv : GA D (D.sp.Y 0) → X.B.I.GA) ∧
      Measurable (ι.toMulEquiv.symm : X.B.I.GA → GA D (D.sp.Y 0)) := by
  have := Formalism.IndefR.PeterssonHilbertSpace.borel_GA (D.sp.Y 0)
  exact ⟨ι.continuous.measurable, ι.symm.continuous.measurable⟩
end Formalism.IndefR.AutomorphicEvaluation
