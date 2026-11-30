-- Prove2me | solution 1 for GlobalTheory.ProjCone.dehom_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:04:08.471325+00:00
-- url     : https://prove2.me/submissions/744b8d00-6618-462c-877c-df59072ab007

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
import Theorems.hex_96.hex_c5.Thm_GlobalTheory_ProjCone_val_dehom_of_isHomogeneous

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
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjCone
theorem _root_.solution (hI : I.IsHomogeneous (homogeneousSubmodule σ ℂ)) (c : σ) {F : MvPolynomial σ ℂ}
    (hF : F ∈ I) : dehom I c F = 0 := by
  rw [← sum_homogeneousComponent F, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  apply HomogeneousLocalization.val_injective
  rw [val_dehom_of_isHomogeneous I c (homogeneousComponent_isHomogeneous n F),
    Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hI hF n), Localization.mk_zero, zero_mul,
    HomogeneousLocalization.val_zero]
end GlobalTheory.ProjCone
