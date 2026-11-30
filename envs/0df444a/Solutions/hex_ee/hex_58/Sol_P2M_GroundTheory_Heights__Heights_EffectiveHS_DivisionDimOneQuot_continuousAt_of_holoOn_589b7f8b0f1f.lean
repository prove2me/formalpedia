-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_holoOn_589b7f8b0f1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:40.355672+00:00
-- url     : https://prove2.me/submissions/668f0956-2059-4551-8fe5-4d0e026f4949

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_b1.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_continuousAt_of_chart_97af3de256a4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution {W : Set X.U} {f : X.U → ℂ} (hf : X.A.HoloOn W f) {j : Fin X.A.n}
    {x : X.U} (hxj : x ∈ (X.A.chart j).source) (hxW : x ∈ W) : ContinuousAt f x := by
  have hl := (X.A.chart j).left_inv hxj
  refine continuousAt_of_chart X.A hxj (hf j _ ⟨(X.A.chart j).map_source hxj, ?_⟩).continuousAt
  show (X.A.chart j).symm (X.A.chart j x) ∈ W
  rw [hl]
  exact hxW
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
