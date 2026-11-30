-- Prove2me | solution 1 for GlobalTheory.ProjCone.basicOpen_ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:57:34.574215+00:00
-- url     : https://prove2.me/submissions/87769b87-dc29-4033-8dda-bbec82193abc

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
import Theorems.hex_4e.hex_93.Thm_ReciprocityTheory_AnForm_R_evaluation_awayToSection_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.ProjCone
variable {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) [GradedAlgebra (quotGrading I)]
namespace GlobalTheory.ProjCone
theorem _root_.solution (c c' : σ) : (Proj (quotGrading I)).basicOpen (ratio I c c') ≤ chart I c' := by
  intro x hx
  have hxc : x ∈ chart I c := (Proj (quotGrading I)).basicOpen_le _ hx
  have h1 := (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ x hxc (ratio I c c')).2 hx
  intro h2
  exact h1 ((evaluation_awayToSection_eq_zero_iff (quotGrading I) (coord I c) x hxc _).2 h2)
end GlobalTheory.ProjCone
