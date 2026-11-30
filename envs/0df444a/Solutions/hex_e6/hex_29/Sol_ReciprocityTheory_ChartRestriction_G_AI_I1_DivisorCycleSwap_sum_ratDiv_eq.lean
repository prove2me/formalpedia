-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap.sum_ratDiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:09:01.9382+00:00
-- url     : https://prove2.me/submissions/a961272c-aad8-476f-885e-036667053976

import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_d5.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Theorems.hex_a3.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_ratDiv_one_eq
import Theorems.hex_7a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_mem_divSupp_of_divCycle_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
open SwapLoc
open ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
namespace ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
theorem _root_.solution (V Z : Ideal (MRingOver F ι)) (f t : MRingOver F ι) :
    (ratDiv V f 1).sum (fun W m => m * ratDiv W t 1 Z) =
      ((∑ W ∈ (divSupp_finite V f).toFinset, divCycle V f W * divCycle W t Z : ℕ) : ℤ) := by
  classical
  have hs : (divCycle V f).support ⊆ (divSupp_finite V f).toFinset := by
    intro W hW
    rw [Finsupp.mem_support_iff] at hW
    exact (divSupp_finite V f).mem_toFinset.mpr (mem_divSupp_of_divCycle_ne_zero hW)
  rw [ratDiv_one_eq, Finsupp.sum_mapRange_index (fun _ => by simp),
    Finsupp.sum_of_support_subset _ hs _ (fun _ _ => by simp)]
  push_cast
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [ratDiv_one_eq, Finsupp.mapRange_apply]
end ReciprocityTheory.ChartRestriction.G.AI.I1.DivisorCycleSwap
