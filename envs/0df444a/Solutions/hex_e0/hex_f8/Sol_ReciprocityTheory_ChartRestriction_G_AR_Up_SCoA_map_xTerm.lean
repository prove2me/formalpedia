-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA.map_xTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:49:23.738673+00:00
-- url     : https://prove2.me/submissions/79cc27ba-1cb6-4e89-bff9-1120106ca136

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
theorem _root_.solution {R S : Type*} [CommSemiring R] [CommSemiring S] (ψ : MvPolynomial ι K →+* R)
    (f : R →+* S) (s : R) (i : ι) (P : Polynomial (MvPolynomial ι K)) :
    f (xTerm ψ s i P) = xTerm (f.comp ψ) (f s) i P := by
  unfold xTerm Polynomial.sum
  simp [map_sum]
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
