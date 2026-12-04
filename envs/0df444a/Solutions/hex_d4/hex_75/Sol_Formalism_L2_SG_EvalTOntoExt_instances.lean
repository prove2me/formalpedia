-- Prove2me | solution 1 for Formalism.L2.SG.EvalTOntoExt.instances
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:08:28.894178+00:00
-- url     : https://prove2.me/submissions/865136a1-74a6-4d4f-a590-0c80ee8a6b40

import Mathlib
import Definitions.hex_8d.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoRep
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Definitions.hex_80.hex_42.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoExt
import Theorems.hex_d2.hex_59.Thm_Formalism_L2_SG_Pf_muf_right
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_be.hex_d3.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_right
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.RowDict Formalism.MainNotions.LeviCoordinates Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTOntoExt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.EvalTOntoExt
theorem _root_.solution : SigmaFinite (X.B.I.muA X.B.μf) ∧ (X.B.I.muA X.B.μf).IsMulLeftInvariant ∧
    (X.B.I.muA X.B.μf).IsMulRightInvariant := by
  have := X.B.sf
  have := X.B.haar
  have := Formalism.L2.SG.Pf.muf_right X
  exact ⟨rr_muA_sigmaFinite X.B.I X.B.μf, rr_muA_left X.B.I X.B.μf, rr_muA_right X.B.I X.B.μf⟩
end Formalism.L2.SG.EvalTOntoExt
