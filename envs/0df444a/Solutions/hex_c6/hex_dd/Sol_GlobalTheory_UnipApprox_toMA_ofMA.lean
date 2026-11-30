-- Prove2me | solution 1 for GlobalTheory.UnipApprox.toMA_ofMA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:11:45.895116+00:00
-- url     : https://prove2.me/submissions/c224f024-00cc-42b0-887a-e6f2744cb04b

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_6d.hex_20.Thm_P2M_GlobalTheory_UnipApprox_frame_cancel__e8d7caf513e3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
namespace GlobalTheory.UnipApprox
theorem _root_.solution (g : (MA I)ˣ) (h : adjA I g * g = 1) : toMA I (ofMA I g h) = g :=
  Prod.ext (funext fun v => frame_cancel' I v _) rfl
end GlobalTheory.UnipApprox
