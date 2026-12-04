-- Prove2me | solution 1 for GlobalTheory.MiS.Check.hypAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:26:35.001963+00:00
-- url     : https://prove2.me/submissions/bf3ad520-079b-49c0-81bc-577c746314ba

import Mathlib
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CxTiesOf
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CornerCoordinateAutomatic
import Theorems.hex_2f.hex_f3.Thm_GlobalTheory_MiS_Check_dcPtG_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mi
open GlobalTheory GlobalTheory.MiS GlobalTheory.MiS.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}
namespace GlobalTheory.MiS.Check
theorem _root_.solution (W : RealPack ex) : HypAt W ↔
    Nonempty (Formalism.L2.SG.JoinSI.JoinSI W.R W.S W.Q) ∧ RowsHoldDcPt3 W.P ∧ W.Q.Rl.Char3 W.Q.F ∧ FramesOKg2 W.Q.Rl :=
  ⟨fun h => ⟨h.1, (dcPtG_iff W).1 h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, W.S.lev, (dcPtG_iff W).2 h.2.1, h.2.2⟩⟩
end GlobalTheory.MiS.Check
