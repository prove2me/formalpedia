-- Prove2me | solution 1 for GlobalTheory.TorsionZero.exists_algHom_of_relations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:59:03.098084+00:00
-- url     : https://prove2.me/submissions/c53a7311-8f23-4d65-9ec2-43fb18654d03

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_76.hex_d8.Thm_GlobalTheory_TorsionZero_exists_homogenisation
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
open MvPolynomial
variable {K R C E σ : Type} [Field K] [CommRing R] [Algebra K R] [CommRing C] [Algebra K C]
  [CommRing E] [Algebra K E]
namespace GlobalTheory.TorsionZero
theorem _root_.solution (r : σ → C) (i : σ) (hi : r i = 1)
    (hr : Function.Surjective (aeval r : MvPolynomial σ K →ₐ[K] C)) (v : σ → K) (hv : v i = 1)
    (h : ∀ n (G : MvPolynomial σ K), G.IsHomogeneous n → aeval r G = 0 → aeval v G = 0) :
    ∃ χ : C →ₐ[K] K, ∀ j, χ (r j) = v j := by
  have hker : ∀ F ∈ RingHom.ker (aeval r : MvPolynomial σ K →ₐ[K] C), aeval v F = 0 := fun F hF => by
    obtain ⟨n, G, hG, hGF⟩ := exists_homogenisation F i
    rw [← hGF K v hv]
    exact h n G hG ((hGF C r hi).trans hF)
  refine ⟨(Ideal.Quotient.liftₐ _ (aeval v) hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective hr).symm.toAlgHom, fun j => ?_⟩
  have e : (Ideal.quotientKerAlgEquivOfSurjective hr).symm (r j) = Ideal.Quotient.mk _ (X j) := by
    rw [AlgEquiv.symm_apply_eq]
    exact (aeval_X r j).symm
  change Ideal.Quotient.liftₐ _ (aeval v) hker ((Ideal.quotientKerAlgEquivOfSurjective hr).symm (r j)) = _
  rw [e]
  exact aeval_X v j
end GlobalTheory.TorsionZero
