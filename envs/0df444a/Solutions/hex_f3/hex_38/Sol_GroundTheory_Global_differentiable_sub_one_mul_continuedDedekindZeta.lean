-- Prove2me | solution 1 for GroundTheory.Global.differentiable_sub_one_mul_continuedDedekindZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:14:45.481605+00:00
-- url     : https://prove2.me/submissions/22cc86cb-49d6-460e-b9cf-570ed58e5861

import Mathlib
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Theorems.hex_39.hex_e2.Thm_GroundTheory_Global_differentiableAt_continuedDedekindZeta
import Theorems.hex_5b.hex_f2.Thm_GroundTheory_Global_tendsto_sub_one_mul_continuedDedekindZeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open HeckeCharacter
namespace GroundTheory.Global
theorem _root_.solution :
    Differentiable ℂ (Function.update (fun s ↦ (s - 1) * continuedDedekindZeta K s) 1
      (dedekindZeta_residue K : ℂ)) := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) univ_mem).1 ⟨?_, ?_⟩
  · refine DifferentiableOn.congr (fun z hz ↦ ?_) fun z hz ↦ Function.update_of_ne hz.2 _ _
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_continuedDedekindZeta K hz.2)).differentiableWithinAt
  · rw [continuousAt_update_same]
    exact tendsto_sub_one_mul_continuedDedekindZeta K
end GroundTheory.Global
