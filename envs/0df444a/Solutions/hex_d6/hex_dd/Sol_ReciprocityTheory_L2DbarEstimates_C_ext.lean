-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.C.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:57:10.922846+00:00
-- url     : https://prove2.me/submissions/54352e46-e560-44e9-bba9-a2ace8c234bf

import Definitions.hex_e5.hex_08.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtWeak
import Definitions.hex_a8.hex_3f.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_RegBall
import Definitions.hex_03.hex_13.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtNull
import Theorems.hex_6d.hex_18.Thm_ReciprocityTheory_L2DbarEstimates_C_extWeak
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal
namespace ReciprocityTheory.L2DbarEstimates.C
theorem _root_.solution : ExtStatement := by
  intro n Ω F u hΩ hF hu hint
  obtain ⟨U, hU, hae⟩ := reg n Ω _ hΩ (extWeak n Ω F u hΩ hF hu hint)
  refine ⟨U, hU, ?_⟩
  have hW : IsOpen (Ω \ {z | F z = 0}) := by
    rw [Set.diff_eq]
    exact hF.continuousOn.isOpen_inter_preimage hΩ isOpen_compl_singleton
  have hae' : (Ω \ {z | F z = 0}).indicator u =ᵐ[volume.restrict (Ω \ {z | F z = 0})] U :=
    ae_restrict_of_ae_restrict_of_subset diff_subset hae
  have hae'' : u =ᵐ[volume.restrict (Ω \ {z | F z = 0})] U := by
    filter_upwards [hae', ae_restrict_mem hW.measurableSet] with z hz hzW
    rw [← hz, Set.indicator_of_mem hzW]
  exact (Measure.eqOn_open_of_ae_eq hae'' hW hu.continuousOn
    (hU.continuousOn.mono diff_subset)).symm
end ReciprocityTheory.L2DbarEstimates.C
