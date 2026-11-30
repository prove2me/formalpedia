-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.lineVert_cone_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:19.73613+00:00
-- url     : https://prove2.me/submissions/342880c4-de19-440b-b6af-c2b7c97b67c2

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_3e.hex_a5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsCompactUnitaryPointsAtPlaceFstMemCompact
import Definitions.hex_79.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DegreeLatticePrimeScaling
import Theorems.hex_98.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_Num_lineVert_prod_weight
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution [Fintype K] (y : (Σ k, ι k) → Ω) {h : MRing ι ℤ} {b : K → ℕ}
    (hh : IsMultiHomog h b) :
    pointConeMap ℤ y h = C (aeval y h) * ∏ k, X k ^ b k := by
  have key : ∀ m ∈ h.support, pointConeMap ℤ y (monomial m (coeff m h)) =
      C (aeval y (monomial m (coeff m h) : MRing ι ℤ)) * ∏ k, X k ^ b k := by
    intro m hm
    have hw : Finsupp.weight (blockWeight ι) m = b := hh (mem_support_iff.mp hm)
    rw [pointConeMap, aeval_monomial, aeval_monomial, ← hw, ← lineVert_prod_weight]
    have e1 : (m.prod fun p e => (C (y p) * X p.1 : MvPolynomial K Ω) ^ e) =
        C (m.prod fun p e => y p ^ e) * m.prod fun p e => (X p.1 : MvPolynomial K Ω) ^ e := by
      simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, map_prod, map_pow]
    rw [e1]
    simp [mul_assoc]
  calc pointConeMap ℤ y h = ∑ m ∈ h.support, pointConeMap ℤ y (monomial m (coeff m h)) := by
        conv_lhs => rw [h.as_sum]
        rw [map_sum]
    _ = ∑ m ∈ h.support, C (aeval y (monomial m (coeff m h) : MRing ι ℤ)) * ∏ k, X k ^ b k :=
        Finset.sum_congr rfl key
    _ = C (aeval y h) * ∏ k, X k ^ b k := by
        conv_rhs => rw [h.as_sum]
        rw [map_sum, map_sum, Finset.sum_mul]
end GlobalTheory.CompanionTheory.Ar.Num
