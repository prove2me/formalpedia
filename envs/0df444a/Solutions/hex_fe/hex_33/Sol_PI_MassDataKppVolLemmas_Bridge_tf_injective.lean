-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Bridge_tf_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:24.977429+00:00
-- url     : https://prove2.me/submissions/044f8e8e-bb3f-40f6-85a7-b55719cdb888

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_73.hex_26.Def_Formalism_PeriodIntegrals_AdBridgeSteps
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Theorems.hex_51.hex_74.Thm_PI_MassDataKppVolLemmas_Bridge_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField IsDedekindDomain Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (hb : AdBridgeIso I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution : Function.Injective (tf I hb) := by
  intro x y hxy
  have h1 : (I.fmat x).map (swapE I) = (I.fmat y).map (swapE I) := by
    rw [← Bridge_mat I hb x, ← Bridge_mat I hb y, hxy]
  have h2 : I.fmat x = I.fmat y := by
    ext i j
    exact (swapE I).injective (congrFun (congrFun h1 i) j)
  exact Subtype.ext (Units.ext h2)
end PI.MassDataKppVolLemmas
