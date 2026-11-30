-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.norm_lt_of_arbB_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:19:40.578397+00:00
-- url     : https://prove2.me/submissions/00b00398-c30b-4e84-bc60-fea9be24f1e9

import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_429215aeaf_15
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {r : ℝ} (hr : 0 < r) {g : Matrix (Fin n) (Fin n) ℂ} (h : arbB r g ≠ 0) :
    ‖g - 1‖ < r := by
  have hlt : hsOne g < r ^ 2 := by
    by_contra hc
    push Not at hc
    exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
  rw [Matrix.norm_lt_iff hr]
  intro i j
  have h1 : ‖(g - 1) i j‖ ^ 2 ≤ hsOne g := by
    unfold hsOne
    calc ‖(g - 1) i j‖ ^ 2 ≤ ∑ j', ‖(g - 1) i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖(g - 1) i j'‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', ‖(g - 1) i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j', ‖(g - 1) i' j'‖ ^ 2) (fun _ _ => by positivity)
            (Finset.mem_univ i)
  have h3 : ‖(g - 1) i j‖ ^ 2 < r ^ 2 := lt_of_le_of_lt h1 hlt
  nlinarith [norm_nonneg ((g - 1) i j)]
end ReciprocityTheory.ChartRestriction.DS
