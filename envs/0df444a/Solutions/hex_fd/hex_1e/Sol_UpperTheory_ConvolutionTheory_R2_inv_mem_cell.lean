-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.inv_mem_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:51:18.011623+00:00
-- url     : https://prove2.me/submissions/03be9d54-d085-4b04-aade-f7381823b334

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_2d.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_FiniteProjectionSingleSame
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_fe.hex_f5.Thm_UpperTheory_ConvolutionTheory_R2_specialLinear_inv_val
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution {g : G1 F} (h : g ∈ Cell F) : g⁻¹ ∈ Cell F := by
  change IsUnit ((g⁻¹).1 1 0)
  rw [specialLinear_inv_val]; exact IsUnit.neg h
end UpperTheory.ConvolutionTheory.R2
