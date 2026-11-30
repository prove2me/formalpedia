-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_gt_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:34:52.297823+00:00
-- url     : https://prove2.me/submissions/b6117a33-493b-45a1-9eff-81aa966fb77a

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_7f.hex_97.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_gt_eq_toFinset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (ph : M → ℝ) (r : ℝ) (c : M → ℂ) (W : M → Set M) (m : ℝ)
    (hS : (zeroSet n g).Finite) (hL : IsLocalData n g ph r W m) (p : M) (hp : p ∈ zeroSet n g)
    (x : M) (hx : x ∈ W p) : gt n z g c W x = c p * jac n z g x := by
  rw [fx_gt_eq_toFinset n z g c W hS x, Finset.sum_eq_single p]
  · rw [Set.indicator_of_mem hx]
  · intro q hq hqp
    have hq' : q ∈ zeroSet n g := (Set.Finite.mem_toFinset hS).mp hq
    have hd := (hL.2 p hp).2.2.2.2 q hq' hqp
    apply Set.indicator_of_notMem
    intro hxq
    exact Set.disjoint_left.mp hd (subset_closure hx) (subset_closure hxq)
  · intro hp'
    exact absurd ((Set.Finite.mem_toFinset hS).mpr hp) hp'
end ReciprocityTheory.L2DbarEstimates.I
