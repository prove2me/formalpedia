-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlaceModel.isVert_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:31:25.319474+00:00
-- url     : https://prove2.me/submissions/ec08bede-fd9a-4832-8dc4-3e24d3c114ac

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlace
import Theorems.hex_4a.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlaceModel_cast_mem_iff
import Theorems.hex_23.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlaceModel_eq_bot_of_irreducible_notMem
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_bc.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_of_unit_off_special_da747d91115e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
theorem _root_.solution {D : ℕ} (h : IsArithVar (mCoordIdeal y) (D + 1)) {ϖ : O} (hϖ : Irreducible ϖ)
    {σ : Type} {S : Finset Nat.Primes} {T : LocPair ι ℤ σ} (hT : T.IsVertOff (mCoordIdeal y) S) :
    (T.map (Int.castRingHom O)).IsVert (pointIdeal O y) ϖ := by
  intro i
  obtain ⟨⟨bf, bg, hbf, hbg, hb⟩, hf, hg, hu⟩ := hT i
  have hC' : (mCoordIdeal y).comap (C : ℤ →+* MRing ι ℤ) = ⊥ := h.2.2.1
  have hhom : ∀ {f : MRing ι ℤ} {b : K → ℕ}, IsMultiHomog f b →
      IsMultiHomog (MvPolynomial.map (Int.castRingHom O) f) b := by
    intro f b h d hd
    refine h fun h0 => hd ?_
    rw [coeff_map, h0, map_zero]
  refine IsVerticalDivisor.of_unit_off_special ⟨bf, bg, hhom hbf, hhom hbg, hb⟩
    (fun h => hf (cast_mem_iff.1 h)) (fun h => hg (cast_mem_iff.1 h)) ?_
  intro W hW hPW hrel hϖW
  have hWp : (W.comap (MvPolynomial.map (Int.castRingHom O))).IsPrime := Ideal.comap_isPrime _ _
  have hPW' : mCoordIdeal y ≤ W.comap (MvPolynomial.map (Int.castRingHom O)) :=
    fun x hx => hPW (cast_mem_iff.2 hx)
  have hrelW : IsRelevant (W.comap (MvPolynomial.map (Int.castRingHom O))) := by
    intro k
    obtain ⟨j, hj⟩ := hrel k
    refine ⟨j, fun h => hj ?_⟩
    have h' : MvPolynomial.map (Int.castRingHom O) (X ⟨k, j⟩ : MRing ι ℤ) ∈ W := h
    rwa [map_X] at h'
  have hbot : W.comap (C : O →+* MRing ι O) = ⊥ :=
    eq_bot_of_irreducible_notMem (Ideal.comap_isPrime _ _) hϖ hϖW
  have hoff : ∀ q ∈ S, (C ((q : ℕ) : ℤ) : MRing ι ℤ) ∉
      W.comap (MvPolynomial.map (Int.castRingHom O)) := by
    intro q _ hq
    have hq' : MvPolynomial.map (Int.castRingHom O) (C ((q : ℕ) : ℤ) : MRing ι ℤ) ∈ W := hq
    rw [map_C] at hq'
    have h0 : Int.castRingHom O ((q : ℕ) : ℤ) ∈ W.comap (C : O →+* MRing ι O) := hq'
    rw [hbot] at h0
    have h1 : Int.castRingHom O ((q : ℕ) : ℤ) = 0 := (Submodule.mem_bot _).1 h0
    have h2 : (C ((q : ℕ) : ℤ) : MRing ι ℤ) ∈ mCoordIdeal y := by
      refine cast_mem_iff (O := O).1 ?_
      rw [map_C, h1, map_zero]
      exact Ideal.zero_mem _
    have h3 : ((q : ℕ) : ℤ) ∈ (mCoordIdeal y).comap (C : ℤ →+* MRing ι ℤ) := h2
    rw [hC'] at h3
    have h4 : ((q : ℕ) : ℤ) = 0 := (Submodule.mem_bot _).1 h3
    exact q.2.ne_zero (by exact_mod_cast h4)
  obtain ⟨u, v, huW, hvW, huv⟩ := hu _ hWp hPW' hrelW hoff
  refine ⟨MvPolynomial.map (Int.castRingHom O) u, MvPolynomial.map (Int.castRingHom O) v,
    huW, hvW, ?_⟩
  have h5 := cast_mem_iff (O := O).2 huv
  rw [map_sub, map_mul, map_mul] at h5
  exact h5
end GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
