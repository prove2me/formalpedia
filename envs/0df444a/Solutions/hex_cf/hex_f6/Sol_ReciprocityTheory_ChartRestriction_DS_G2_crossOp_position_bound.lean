-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.crossOp_position_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:38.344075+00:00
-- url     : https://prove2.me/submissions/2445e8a6-8077-4747-81f2-9e843e384c29

import Definitions.hex_2a.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CrossOpSlotBound
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_9f.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_NcVOneDecomp
import Definitions.hex_36.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpEigGap
import Definitions.hex_07.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_Numerics
import Definitions.hex_47.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpSlotBound
import Theorems.hex_20.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_G2_Wp_bound
import Theorems.hex_1d.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Wp_bound
import Theorems.hex_42.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_slt_big_one_eq_zero
import Theorems.hex_cc.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_slt_crossOp
import Theorems.hex_4a.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_slt_eq_slice
import Theorems.hex_5d.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_slt_inner_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hmono : StrictAnti lam) {h : ℝ} (hh : GapAtLeast ε lam h)
    (hbig : 2 * (n : ℝ) < h) {k : ℕ} (i : Fin k) {P : Big n k M} (hP : ∀ κ, slice i κ P ∈ Wp ε E V) :
    2 * (h - n + 1) * ‖P‖ ^ 2 ≤ 2 * RCLike.re (inner ℂ (crossOp ε E k i P) P) := by
  classical
  have hslt : ∀ r, slt i r P ∈ Wp ε E V := by
    intro r
    rcases isEmpty_or_nonempty (Fin n × Fin n) with he | ⟨⟨p⟩⟩
    · rw [slt_big_one_eq_zero he (slt i r P)]
      exact Submodule.zero_mem _
    · rw [slt_eq_slice i r p P]
      exact hP _
  have h1 : ‖P‖ ^ 2 = ∑ r, ‖slt i r P‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, slt_inner_eq_sum i P P, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [@norm_sq_eq_re_inner ℂ]
  have h2 : inner ℂ (crossOp ε E k i P) P =
      ∑ r, inner ℂ (crossOp ε E 1 0 (slt i r P)) (slt i r P) := by
    rw [slt_inner_eq_sum i]
    simp only [slt_crossOp]
  rw [h1, h2, map_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => Wp_bound hE hU hV hmono hh hbig (hslt r)
end ReciprocityTheory.ChartRestriction.DS.G2
