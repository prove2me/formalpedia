-- Prove2me | solution 1 for GlobalTheory.T.gaussian_temperate_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:41.717016+00:00
-- url     : https://prove2.me/submissions/34031899-f3d0-4a4f-87e0-edfbf99e8a9c

import Mathlib
import Definitions.hex_9a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianTemperateGrowth
import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_f2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianTemperateGrowthStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_95.hex_7f.Thm_GlobalTheory_QuadPhase_hasTemperateGrowth_quadPhase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ArchSch
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Q : LinearMap.BilinForm ℝ V)
    (L : V →ₗ[ℝ] ℝ) (c : ℝ), Function.HasTemperateGrowth (fun x : V => ech (Q x x + L x + c)) := by
  first | exact @GlobalTheory.QuadPhase.hasTemperateGrowth_quadPhase | exact GlobalTheory.QuadPhase.hasTemperateGrowth_quadPhase | (intros; apply GlobalTheory.QuadPhase.hasTemperateGrowth_quadPhase <;> assumption)
end _root_.GlobalTheory.T
