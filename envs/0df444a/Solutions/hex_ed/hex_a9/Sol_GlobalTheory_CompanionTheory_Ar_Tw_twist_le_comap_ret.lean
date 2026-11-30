-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.twist_le_comap_ret
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:46:59.837163+00:00
-- url     : https://prove2.me/submissions/7e9a07ea-df64-469f-adbf-a90a18fd50b2

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Theorems.hex_05.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Tw_ret_inc
import Theorems.hex_63.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Tw_ret_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (p : ℕ) (W : Ideal (MRing ι)) : twist p W ≤ W.comap ret := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) ?_
  · rw [Ideal.mem_comap, Ideal.mem_comap, ret_inc]; exact hf
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    show quad p ∈ W.comap ret
    rw [Ideal.mem_comap, ret_quad]; exact W.zero_mem
end GlobalTheory.CompanionTheory.Ar.Tw
