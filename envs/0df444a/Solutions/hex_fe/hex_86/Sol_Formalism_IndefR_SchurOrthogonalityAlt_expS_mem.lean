-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.expS_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:21:43.454917+00:00
-- url     : https://prove2.me/submissions/5f0e0545-3b41-4203-9252-9475a432a0d7

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Theorems.hex_f4.hex_f2.Thm_CCRuleCW_exp_mem_UH
import Theorems.hex_73.hex_78.Thm_CCRuleCW_lie_smul
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Zᴴ * Jm ε + Jm ε * Z = 0) (t : ℝ) :
    inUJ ε (NormedSpace.exp (t • Z)) := by
  have h := CCRuleCW.lie_smul (Jm ε) Z hZ t
  rw [Complex.coe_smul] at h
  exact CCRuleCW.exp_mem_UH (Jm ε) (t • Z) h
end Formalism.IndefR.SchurOrthogonalityAlt
