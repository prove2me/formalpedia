-- Prove2me | solution 1 for GlobalTheory.ProjCone.val_dehom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:14:15.808828+00:00
-- url     : https://prove2.me/submissions/fd27abda-f5f2-4920-91b0-c9c07ee5b09d

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
import Theorems.hex_71.hex_2e.Thm_GlobalTheory_ProjCone_mk_pow_eq_mul_invCoord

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
theorem _root_.solution (c : σ) (f : MvPolynomial σ ℂ) :
    (dehom I c f).val = eval₂ (algebraMap ℂ (Localization.Away (coord I c)))
      (fun q => Localization.mk (coord I q) 1 * invCoord I c) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [dehom, coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply]
    rw [HomogeneousLocalization.algebraMap_eq]
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ ⧸ I)
      (Localization.Away (coord I c)), ← Localization.mk_one_eq_algebraMap]
    rfl
  | add f g hf hg =>
    simp only [map_add, HomogeneousLocalization.val_add, hf, hg, eval₂_add]
  | mul_X f q hf =>
    rw [map_mul, HomogeneousLocalization.val_mul, hf, eval₂_mul, eval₂_X]
    congr 1
    simp only [dehom, coe_eval₂Hom, eval₂_X, awayRatio, HomogeneousLocalization.Away.val_mk]
    rw [mk_pow_eq_mul_invCoord, pow_one]
end GlobalTheory.ProjCone
