-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA.xTerm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:49:26.573802+00:00
-- url     : https://prove2.me/submissions/bfe4b87e-25d1-4931-98fc-6cb40439e41e

import Mathlib
import Definitions.hex_60.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
open MvPolynomial
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [Fintype ι]
  {K : Type*} [CommSemiring K] (σ : K →+* ℂ)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
theorem _root_.solution {R : Type*} [CommSemiring R] (ψ : MvPolynomial ι K →+* R) (s : R) (i : ι)
    (P Q : Polynomial (MvPolynomial ι K)) : xTerm ψ s i (P + Q) = xTerm ψ s i P + xTerm ψ s i Q := by
  unfold xTerm
  exact Polynomial.sum_add_index _ _ _ (by simp) (by intros; simp [add_mul])
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
