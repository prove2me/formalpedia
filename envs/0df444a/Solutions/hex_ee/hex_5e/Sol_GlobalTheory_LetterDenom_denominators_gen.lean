-- Prove2me | solution 1 for GlobalTheory.LetterDenom.denominators_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:41:35.89213+00:00
-- url     : https://prove2.me/submissions/2dbebdd9-7c68-45d2-8256-9a8dfd5820d7

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Theorems.hex_cd.hex_82.Thm_GlobalTheory_LetterDenom_exists_map_eq_of_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterDenom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable (Dw : Datum H) (V K : Type) [CommRing V] [IsDomain V] [Field K] {ϖ : V}
namespace GlobalTheory.LetterDenom
theorem _root_.solution {σ R L S S' : Type} [CommRing R] [CommRing L] [CommRing S] [CommRing S'] [IsDomain S]
    [Algebra (MvPolynomial σ R) S] (c Δ : MvPolynomial σ R) [IsLocalization.Away (c * Δ) S]
    (hinj : Function.Injective (algebraMap (MvPolynomial σ R) S))
    (j : MvPolynomial σ L →+* S') (hj : Function.Injective j) (a : σ → R) (ha : MvPolynomial.eval a Δ = 1)
    (φ : R →+* L) (hφ : Function.Injective φ) (ψ : S →+* S')
    (hψ : ∀ B, ψ (algebraMap (MvPolynomial σ R) S B) = j (MvPolynomial.map φ B))
    (f : S) (P : MvPolynomial σ L) (hP : j P = ψ f) :
    ∃ (N : ℕ) (G : MvPolynomial σ R), f * algebraMap (MvPolynomial σ R) S c ^ N = algebraMap _ S G := by
  obtain ⟨N, G₀, hf⟩ := IsLocalization.Away.surj (c * Δ) f
  have h3 := congrArg ψ hf
  rw [map_mul ψ, ← map_pow, ← hP, hψ, hψ, ← map_mul] at h3
  have h4 := hj h3
  have h5 : MvPolynomial.map φ (Δ ^ N) * (P * MvPolynomial.map φ (c ^ N)) = MvPolynomial.map φ G₀ := by
    rw [← h4, mul_pow, map_mul]; ring
  obtain ⟨Q, hQ⟩ := exists_map_eq_of_eval φ a _ _ _ (by rw [map_pow, ha, one_pow]) h5
  rw [← hQ, ← map_mul] at h5
  have h6 := MvPolynomial.map_injective φ hφ h5
  refine ⟨N, Q, ?_⟩
  have hu : IsUnit (algebraMap _ S (c * Δ)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu
  have hu' : IsUnit (algebraMap _ S (Δ ^ N)) := by
    rw [map_pow]
    exact (isUnit_of_mul_isUnit_right hu).pow N
  apply hu'.mul_left_cancel
  rw [← map_mul, h6, ← hf, map_mul, map_pow, mul_pow]
  ring
end GlobalTheory.LetterDenom
