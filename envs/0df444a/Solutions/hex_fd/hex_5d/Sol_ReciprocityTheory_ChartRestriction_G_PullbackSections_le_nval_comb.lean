-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.le_nval_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:40:14.87458+00:00
-- url     : https://prove2.me/submissions/84d52014-fedc-46ed-806a-75698ef622c4

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_le_nval_sum
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K'] [Algebra V K']
  [IsFractionRing V K']
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (e : ℕ) {ι : Type} [Fintype ι] (cf S : ι → K') (r : EReal) (hc : ∀ i, 0 ≤ nval V e (cf i))
    (hS : ∀ i, r ≤ nval V e (S i)) : r ≤ nval V e (∑ i, cf i * S i) := by
  classical
  refine le_nval_sum e Finset.univ _ r (fun i _ => ?_)
  have hc' := hc i
  have hS' := hS i
  unfold nval at hc' hS' ⊢
  by_cases h0 : cf i * S i = 0
  · rw [if_pos h0]; exact le_top
  rw [if_neg h0]
  have hcf : cf i ≠ 0 := left_ne_zero_of_mul h0
  have hSi : S i ≠ 0 := right_ne_zero_of_mul h0
  rw [if_neg hcf] at hc'
  rw [if_neg hSi] at hS'
  refine hS'.trans (EReal.coe_le_coe_iff.2 ?_)
  have hc'' := EReal.coe_nonneg.1 hc'
  have h2 : ((vV V (cf i) : ℤ) : ℝ) / (e : ℝ) + ((vV V (S i) : ℤ) : ℝ) / (e : ℝ) =
      ((vV V (cf i * S i) : ℤ) : ℝ) / (e : ℝ) := by
    unfold vV
    rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hcf) ((Valuation.ne_zero_iff _).2 hSi)]
    push_cast
    ring
  rw [← h2]
  linarith
end ReciprocityTheory.ChartRestriction.G.PullbackSections
