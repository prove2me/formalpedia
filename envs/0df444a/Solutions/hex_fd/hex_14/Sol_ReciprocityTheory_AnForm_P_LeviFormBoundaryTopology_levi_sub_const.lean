-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.levi_sub_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:46:36.605409+00:00
-- url     : https://prove2.me/submissions/40702263-7d72-4c53-8e7f-a85a8345f33d

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
theorem _root_.solution {D : ℕ} (f : (Fin D → ℂ) → ℝ) (a : ℝ) (z w : Fin D → ℂ) :
    levi (fun y => f y - a) z w = levi f z w := by
  unfold levi
  rw [show fderiv ℝ (fun y => f y - a) = fderiv ℝ f from funext fun _ => fderiv_sub_const a]
end ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
