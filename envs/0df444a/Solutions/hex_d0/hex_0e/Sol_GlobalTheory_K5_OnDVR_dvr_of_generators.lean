-- Prove2me | solution 1 for GlobalTheory.K5.OnDVR.dvr_of_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:02:23.216464+00:00
-- url     : https://prove2.me/submissions/c6db3cb6-26f4-423b-999d-1007ae2771fb

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Theorems.hex_d7.hex_a6.Thm_GlobalTheory_K5_OnDVR_dvr_of_span_maximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.OnDVR
theorem _root_.solution {R S F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Field F] (ℓ m N : ℕ) [Fact ℓ.Prime]
    (hp : Irreducible (ℓ : R)) (hinj : Function.Injective (algebraMap R S)) (x y : S) (q : R)
    (hx : aeval x (cyclotomic (ℓ ^ (m + 1)) R) = 0) (hy : y ^ N = algebraMap R S q)
    (hgen : Algebra.adjoin R {x, y} = ⊤) (φ : R →+* F) (hφ : φ ℓ = 0) (hN : N ≠ 0)
    (hirr : Irreducible (X ^ N - C (φ q))) :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S ∧ Irreducible (x - 1) := by
  haveI : Nontrivial S := hinj.nontrivial
  haveI : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  have hm : IsLocalRing.maximalIdeal R = Ideal.span {(ℓ : R)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hp
  have hdvd : (x - 1) ∣ (ℓ : S) := by
    have h1 := sub_dvd_eval_sub x 1 ((cyclotomic (ℓ ^ (m + 1)) R).map (algebraMap R S))
    rw [eval_map_algebraMap, hx, map_cyclotomic, eval_one_cyclotomic_prime_pow, zero_sub,
      dvd_neg] at h1
    exact h1
  have hx1 : x ^ (ℓ ^ (m + 1)) = 1 := by
    obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one (ℓ ^ (m + 1)) R
    have := congrArg (aeval x) hg
    rw [map_mul, hx, zero_mul] at this
    simpa [sub_eq_zero] using this
  have hall : ∀ M : Ideal S, M.IsMaximal → x - 1 ∈ M := by
    intro M hM
    have hc : M.comap (algebraMap R S) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
    have hpM : (ℓ : S) ∈ M := by
      have : (ℓ : R) ∈ M.comap (algebraMap R S) := by
        rw [hc, hm]; exact Ideal.mem_span_singleton_self _
      simpa using this
    haveI : IsDomain (S ⧸ M) := Ideal.Quotient.isDomain M
    haveI : CharP (S ⧸ M) ℓ := by
      refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
      rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem]
      exact hpM
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply eq_zero_of_pow_eq_zero (n := ℓ ^ (m + 1))
    rw [map_sub, map_one, sub_pow_char_pow, ← map_pow, hx1, map_one, one_pow, sub_self]
  have hnil : ¬ IsNilpotent (x - 1) := by
    intro h
    obtain ⟨c, hc⟩ := hdvd
    have : IsNilpotent (ℓ : S) := by
      rw [hc]; exact (Commute.all _ _).isNilpotent_mul_right h
    obtain ⟨k, hk⟩ := this
    have h2 : algebraMap R S ((ℓ : R) ^ k) = algebraMap R S 0 := by simpa using hk
    exact hp.ne_zero (eq_zero_of_pow_eq_zero (hinj h2))
  refine dvr_of_span_maximal (x - 1) ?_ hall hnil
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  have hne : Ideal.span {x - 1} ≠ ⊤ := fun h =>
    hM.ne_top (top_le_iff.1 (h ▸ (Ideal.span_singleton_le_iff_mem _).2 (hall M hM)))
  set J : Ideal S := Ideal.span {x - 1} with hJ
  haveI : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hne
  have hkF : ∀ a ∈ IsLocalRing.maximalIdeal R, φ a = 0 := by
    intro a ha
    rw [hm] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, hφ, zero_mul]
  have hkS : ∀ a ∈ IsLocalRing.maximalIdeal R,
      ((Ideal.Quotient.mk J).comp (algebraMap R S)) a = 0 := by
    intro a ha
    rw [hm] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    have : ((Ideal.Quotient.mk J).comp (algebraMap R S)) (ℓ : R) = 0 := by
      rw [RingHom.comp_apply, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.2 hdvd
    rw [map_mul, this, zero_mul]
  let φ' : IsLocalRing.ResidueField R →+* F := Ideal.Quotient.lift _ φ hkF
  let ψ : IsLocalRing.ResidueField R →+* S ⧸ J := Ideal.Quotient.lift _ _ hkS
  have hψ : ∀ r, ψ (IsLocalRing.residue R r) = Ideal.Quotient.mk J (algebraMap R S r) :=
    fun r => rfl
  let f : Polynomial (IsLocalRing.ResidueField R) := X ^ N - C (IsLocalRing.residue R q)
  have hf : Irreducible f := by
    refine Monic.irreducible_of_irreducible_map φ' f (monic_X_pow_sub_C _ hN) ?_
    have : φ' (IsLocalRing.residue R q) = φ q := rfl
    simpa [f, this] using hirr
  haveI : Fact (Irreducible f) := ⟨hf⟩
  have hroot : f.eval₂ ψ (Ideal.Quotient.mk J y) = 0 := by
    simp only [f, eval₂_sub, eval₂_pow, eval₂_X_pow, eval₂_X, eval₂_C, hψ]
    rw [← map_pow, hy, sub_self]
  let θ : AdjoinRoot f →+* S ⧸ J := AdjoinRoot.lift ψ _ hroot
  have hsurj : Function.Surjective θ := by
    intro t
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hs : s ∈ Algebra.adjoin R {x, y} := hgen ▸ Algebra.mem_top
    show Ideal.Quotient.mk J s ∈ θ.range
    induction hs using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · have : Ideal.Quotient.mk J z = 1 := by
          rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
          exact Ideal.mem_span_singleton_self _
        rw [this]; exact one_mem _
      · exact ⟨AdjoinRoot.root f, AdjoinRoot.lift_root hroot⟩
    | algebraMap r => exact ⟨AdjoinRoot.of f (IsLocalRing.residue R r), AdjoinRoot.lift_of hroot⟩
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  have hfield : IsField (S ⧸ J) :=
    (RingEquiv.ofBijective θ ⟨θ.injective, hsurj⟩).symm.toMulEquiv.isField (Field.toIsField _)
  exact Ideal.Quotient.maximal_of_isField J hfield
end GlobalTheory.K5.OnDVR
