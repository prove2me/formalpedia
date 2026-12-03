-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3.flag_m3_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:46:05.835156+00:00
-- url     : https://prove2.me/submissions/f664ad3c-92dd-422d-a0b2-19e98e7435cf

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_cc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamilyStatement
import Definitions.hex_c1.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagM3PadicGlobal
import Theorems.hex_e9.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_finite_primes_containing
import Theorems.hex_57.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_exists_card_residue
import Theorems.hex_db.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_prime_ne_zero_field
import Theorems.hex_68.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Num_PlacesFlagM3_flag_m3_padic_of_family
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (A : Type) [CommRing A] [Algebra A Ω] [IsDedekindDomain A] [Module.Finite ℤ A], Function.Injective (algebraMap A Ω) → HasConstants ℤ A y → ∀ D : ℕ, IsArithVar (mCoordIdeal y) (D + 1) → ∀ (p : Nat.Primes) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (φ : Equiv.Perm (Ψ ⊕ Ψ)) (S : Finset Nat.Primes) (T : LocPair ι ℤ (Ψ × Fin N)), T.IsVertOff (mCoordIdeal y) S → (AtPlacesOver A Ω p fun O _ _ _ _ => FlagChernComparison (pointIdeal O y) D p j φ (T.map (Int.castRingHom O))) → FlagChernComparison (extTo (ZP p) (mCoordIdeal y)) D p j φ (T.map (Int.castRingHom (ZP p))) := by
  intro K _ _ ι _ Ω _ y A _ _ _ _ hinj hc D hv p Ψ _ _ N j φ S T hT hpl
  have hpΩ := prime_ne_zero_field hv.2.2.1 p
  have hpA : ((p : ℕ) : A) ≠ 0 := fun h => hpΩ (by
    have := congrArg (algebraMap A Ω) h
    simpa using this)
  haveI hfin := finite_primes_containing hpA
  letI : Fintype {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n} := Fintype.ofFinite _
  haveI hpr : ∀ l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n}, (l.1).IsPrime := fun l => l.2.1
  have hne : ∀ l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n}, l.1 ≠ ⊥ := fun l h =>
    hpA (by simpa [h] using l.2.2)
  haveI hdom : ∀ l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n},
      IsDomain (Localization.AtPrime l.1) := fun l =>
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)
  haveI hdvr : ∀ l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n},
      IsDiscreteValuationRing (Localization.AtPrime l.1) := fun l =>
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A (hne l) _
  have hunit : ∀ (l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n}) (s : (l.1).primeCompl),
      IsUnit (algebraMap A Ω s) := fun l s => by
    refine IsUnit.mk0 _ fun h => s.2 ?_
    have : (s : A) = 0 := hinj (by simpa using h)
    simp [this]
  letI halg : ∀ l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n},
      Algebra (Localization.AtPrime l.1) Ω := fun l =>
    (IsLocalization.lift (M := (l.1).primeCompl) (S := Localization.AtPrime l.1) (hunit l)).toAlgebra
  haveI htow : ∀ l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n},
      IsScalarTower A (Localization.AtPrime l.1) Ω := fun l =>
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq (hunit l) a).symm
  choose fd hfd using fun l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n} =>
    exists_card_residue p hpA l.1 l.2.2
  have hloc : ∀ l : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n},
      FlagChernComparison (pointIdeal (Localization.AtPrime l.1) y) D p j φ
        (T.map (Int.castRingHom (Localization.AtPrime l.1))) := fun l =>
    hpl l.1 l.2.2 (Localization.AtPrime l.1)
  have hcov : ∀ n : Ideal A, n.IsPrime → (((p : ℕ) : A) ∈ n ↔
      n ∈ Set.range (Subtype.val : {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n} → Ideal A)) := by
    intro n hn
    exact ⟨fun h => ⟨⟨n, hn, h⟩, rfl⟩, by rintro ⟨l, rfl⟩; exact l.2.2⟩
  exact flag_m3_padic_of_family hinj hc D hv p j φ S T hT {n : Ideal A // n.IsPrime ∧ ((p : ℕ) : A) ∈ n}
    Subtype.val Subtype.val_injective hcov (fun l => Localization.AtPrime l.1) fd hfd hloc
end GlobalTheory.CompanionTheory.Ar.Num.PlacesFlagM3
