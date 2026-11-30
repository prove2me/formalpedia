-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.span_forms_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:15:52.873809+00:00
-- url     : https://prove2.me/submissions/58952f04-6a3a-4928-8cae-7425ec852064

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt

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
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {P : Ideal (MRingOver F ι)}
    (hP : P.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) :
    P = Ideal.span {x | x ∈ P ∧ ∃ d, x ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) d} := by
  classical
  apply le_antisymm
  · intro r hr
    rw [← DirectSum.sum_support_decompose (weightedHomogeneousSubmodule F (mw (ι := ι))) r]
    exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨hP i hr, i, SetLike.coe_mem _⟩
  · rw [Ideal.span_le]
    rintro x ⟨hx, -⟩
    exact hx
end ReciprocityTheory.ChartRestriction.G.AI.I1
