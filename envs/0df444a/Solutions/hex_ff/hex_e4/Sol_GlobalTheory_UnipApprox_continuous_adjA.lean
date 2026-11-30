-- Prove2me | solution 1 for GlobalTheory.UnipApprox.continuous_adjA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:56:53.52974+00:00
-- url     : https://prove2.me/submissions/56f18250-6dd6-48e7-9163-5b2edb60eb4d

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_c7.hex_8e.Thm_GlobalTheory_UnipApprox_continuous_adj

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
variable [TopologicalSpace (Bf I)] [IsTopologicalRing (Bf I)]
namespace GlobalTheory.UnipApprox
theorem _root_.solution (hσ : Continuous (sf I)) : Continuous (adjA I) :=
  (continuous_pi fun v => (continuous_adj Complex.continuous_conj _ _).comp (continuous_apply v)).prodMap
    (continuous_adj hσ _ _)
end GlobalTheory.UnipApprox
