-- Prove2me | solution 1 for GlobalTheory.Core.AtG.BuiltModel.cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:01.905703+00:00
-- url     : https://prove2.me/submissions/f7f37c05-cb3f-4ef0-b1fa-cf930169fa57

import Mathlib
import Definitions.hex_dd.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltGIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsBuiltAndNot
import Theorems.hex_bc.hex_96.Thm_GlobalTheory_Core_AtG_builtG_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG GlobalTheory.Core.AtG.BuiltModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre}
namespace GlobalTheory.Core.AtG.BuiltModel
theorem _root_.solution {D : D7} {EX : ErrX D} (h : BuiltG D EX) (i : Fin 2) :
    ((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E) ∣ EX.piG i - 1 :=
  builtG_ind (Q := fun D EX => ((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E) ∣ EX.piG i - 1)
    (fun _ X _ _ _ _ _ _ EX e => by rw [e]; exact X.piG_cong i) h
end GlobalTheory.Core.AtG.BuiltModel
