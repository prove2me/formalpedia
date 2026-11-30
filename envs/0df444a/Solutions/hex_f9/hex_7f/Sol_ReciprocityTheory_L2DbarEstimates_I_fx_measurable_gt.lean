-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_measurable_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:51:33.557778+00:00
-- url     : https://prove2.me/submissions/7fec12af-7287-4284-94f4-6c7f1927bdb6

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_15.hex_49.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_continuous_jac
import Theorems.hex_7f.hex_97.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_gt_eq_toFinset
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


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
theorem _root_.solution {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (n : ℕ) (z : M → V n) (hz : IsLocalHomeomorph z)
    (g : Fin n → M → ℂ) (hg : ∀ i, Holo n z (g i)) (ph : M → ℝ) (r : ℝ) (c : M → ℂ)
    (W : M → Set M) (m : ℝ) (hS : (zeroSet n g).Finite) (hL : IsLocalData n g ph r W m) :
    Measurable (gt n z g c W) := by
  have hjac := (fx_continuous_jac n z hz g hg).measurable
  have e : gt n z g c W = fun x => ∑ q ∈ hS.toFinset, (W q).indicator (fun y => c q * jac n z g y) x :=
    funext (fx_gt_eq_toFinset n z g c W hS)
  rw [e]
  refine Finset.measurable_sum _ fun q hq => ?_
  have hq' : q ∈ zeroSet n g := (Set.Finite.mem_toFinset hS).mp hq
  exact (measurable_const.mul hjac).indicator ((hL.2 q hq').1.measurableSet)
end ReciprocityTheory.L2DbarEstimates.I
