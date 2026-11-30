-- Prove2me | solution 1 for PositivityTheory.HtPt.Plen.length_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:46.947142+00:00
-- url     : https://prove2.me/submissions/ce59423a-07fd-4adb-a99e-b2b57a92a861

import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_a9.hex_1f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PlenPlaces
import Theorems.hex_1c.hex_0b.Thm_PositivityTheory_HtPt_Plen_inertiaDeg_mul
import Theorems.hex_fa.hex_98.Thm_PositivityTheory_HtPt_Plen_deg_ofHeightOneSpectrum
import Theorems.hex_c1.hex_70.Thm_GroundTheory_FunctionField_Place_exists_ord_eq_one
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_a4.hex_db.Thm_GroundTheory_FunctionField_Place_ord_nonneg_iff
import Theorems.hex_e0.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiniteBirationalLength_length_quot_maximal_eq_inertiaDeg_25d10f246ff4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


section
namespace PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing IsDedekindDomain GroundTheory.Heights₂.Heights
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
private theorem length_quotient_pow_eq_mul_inertiaDeg {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsDedekindDomain B] [Algebra A B] [Module.Finite A B] (P : Ideal B) [P.IsMaximal]
    (hP : P ≠ ⊥) (n : ℕ) :
    Module.length A (B ⧸ P ^ n) = n * ((P.inertiaDeg A : ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    have : Subsingleton (B ⧸ P ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [Module.length_eq_zero]
    simp
  | succ n ih =>
    obtain ⟨a, ha, hna⟩ : ∃ a ∈ P ^ n, a ∉ P ^ (n + 1) := by
      by_contra h
      push_neg at h
      exact (Ideal.pow_succ_lt_pow hP n).not_ge h
    let φ : (B ⧸ P) →ₗ[B] (B ⧸ P ^ (n + 1)) :=
      Submodule.mapQ P (P ^ (n + 1)) (LinearMap.mulLeft B a) (by
        intro x hx
        simp only [Submodule.mem_comap, LinearMap.mulLeft_apply]
        rw [pow_succ]
        exact Ideal.mul_mem_mul ha hx)
    let ψ : (B ⧸ P ^ (n + 1)) →ₗ[B] (B ⧸ P ^ n) :=
      Submodule.factor (Ideal.pow_le_pow_right n.le_succ)
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective P x
      have h1 : a * c ∈ P ^ (n + 1) := by
        have := hx
        simp only [φ, Submodule.mapQ_apply, LinearMap.mulLeft_apply,
          Submodule.Quotient.mk_eq_zero] at this
        exact this
      rw [Submodule.Quotient.mk_eq_zero]
      exact (Ideal.IsPrime.mem_pow_mul P h1).resolve_left hna
    have hψ : Function.Surjective ψ := Submodule.factor_surjective _
    have hex : Function.Exact φ ψ := by
      intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (P ^ (n + 1)) y
      constructor
      · intro hy
        have hy' : y ∈ P ^ n := by
          change (Submodule.Quotient.mk y : B ⧸ P ^ n) = 0 at hy
          rwa [Submodule.Quotient.mk_eq_zero] at hy
        have hsup : y ∈ Ideal.span {a} ⊔ P ^ (n + 1) := by
          have ha' : Ideal.span {a} ≤ P ^ n := (Ideal.span_singleton_le_iff_mem _).mpr ha
          have hna' : ¬ Ideal.span {a} ≤ P ^ (n + 1) := fun h =>
            hna ((Ideal.span_singleton_le_iff_mem _).mp h)
          have hspan0 : Ideal.span {a} ≠ ⊥ := fun h => hna' (h ▸ bot_le)
          have hirr : Irreducible P := ((Ideal.prime_iff_isPrime hP).mpr inferInstance).irreducible
          rw [sup_comm, Ideal.irreducible_pow_sup hspan0 hirr, Ideal.count_normalizedFactors_eq ha' hna',
            min_eq_left n.le_succ]
          exact hy'
        obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hsup
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hu
        refine ⟨Submodule.Quotient.mk c, ?_⟩
        simp only [φ, Submodule.mapQ_apply, LinearMap.mulLeft_apply]
        rw [Submodule.Quotient.eq]
        have : a * c - (c * a + z) = -z := by ring
        rw [this]
        exact neg_mem hz
      · rintro ⟨x, hx⟩
        rw [← hx]
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective P x
        change (Submodule.Quotient.mk (a * c) : B ⧸ P ^ n) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Ideal.mul_mem_right c _ ha
    have hlen := Module.length_eq_add_of_exact (φ.restrictScalars A) (ψ.restrictScalars A) hφ hψ hex
    rw [hlen, ih, GroundTheory.Heights₂.Heights.NumbersDVR.FiniteBirationalLength.length_quot_maximal_eq_inertiaDeg P]
    push_cast
    ring
private theorem valuation_eq_of_isEquiv_of_uniformizers {K : Type} [Field K]
    (v w : Valuation K (WithZero (Multiplicative ℤ))) (h : v.IsEquiv w)
    (π : K) (hπ : v π = WithZero.exp (-1)) (ρ : K) (hρ : w ρ = WithZero.exp (-1)) :
    v = w := by
  have key : ∀ x y : K, v x = v y → w x = w y := fun x y hxy => h.val_eq.mp hxy
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hexp : ∀ (c : ℤ) (a : ℤ), (WithZero.exp c) ^ a = WithZero.exp (a * c) := by
    intro c a
    rw [← WithZero.exp_zsmul, smul_eq_mul]
  have hvπ : ∀ a : ℤ, v (π ^ a) = WithZero.exp (-a) := by
    intro a
    rw [map_zpow₀, hπ, hexp]
    ring_nf
  have hwπ0 : w π ≠ 0 := (Valuation.ne_zero_iff w).mpr hπ0
  have hwπ : w π = WithZero.exp (WithZero.log (w π)) := (WithZero.exp_log hwπ0).symm
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    exact WithZero.exp_ne_zero hρ.symm
  have hvρ : v ρ = WithZero.exp (WithZero.log (v ρ)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hρ0)).symm
  have h1 : w ρ = w (π ^ (-WithZero.log (v ρ))) := key _ _ (by rw [hvπ, neg_neg]; exact hvρ)
  rw [hρ, map_zpow₀, hwπ, hexp, WithZero.exp_inj] at h1
  have hc : WithZero.log (w π) = 1 ∨ WithZero.log (w π) = -1 := by
    have hm : WithZero.log (w π) * WithZero.log (v ρ) = 1 := by linear_combination h1
    exact Int.eq_one_or_neg_one_of_mul_eq_one hm
  have hc' : WithZero.log (w π) = -1 := by
    rcases hc with hc | hc
    · exfalso
      have hle : v π ≤ v 1 := by
        rw [hπ, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
        norm_num
      have hle' := (h π 1).mp hle
      rw [hwπ, hc, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle'
      norm_num at hle'
    · exact hc
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hvx : v x = WithZero.exp (WithZero.log (v x)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hx)).symm
  have h2 : w x = w (π ^ (-WithZero.log (v x))) := key _ _ (by rw [hvπ, neg_neg]; exact hvx)
  rw [h2, map_zpow₀, hwπ, hexp, hc', hvx, WithZero.log_exp]
  ring_nf
private theorem place_valuation_valuationSubring_eq_ring {k K : Type} [Field k] [Field K] [Algebra k K]
    [IsFunctionField k K] (v : Place k K) : v.valuation.valuationSubring = v.ring := by
  ext x
  rw [Valuation.mem_valuationSubring_iff]
  by_cases hx : x = 0
  · simp only [hx, map_zero, zero_le', true_iff]
    exact v.ring.zero_mem
  · rw [← v.ord_nonneg_iff hx, Place.ord]
    have hne : v.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    conv_lhs => rw [← WithZero.exp_log hne]
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
private theorem ofHeightOneSpectrum_valuation_eq {k K B : Type} [Field k] [Field K] [Algebra k K]
    [IsFunctionField k K] [CommRing B] [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K]
    (hk : ∀ c : k, algebraMap k K c ∈ (algebraMap B K).range) (P : HeightOneSpectrum B) :
    (Place.ofHeightOneSpectrum B hk P).valuation = P.valuation K := by
  set v := Place.ofHeightOneSpectrum B hk P with hv
  obtain ⟨π, hπ⟩ := v.exists_ord_eq_one
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [v.ord_zero] at hπ
    exact zero_ne_one hπ
  obtain ⟨ρ, hρ⟩ := P.valuation_exists_uniformizer K
  refine valuation_eq_of_isEquiv_of_uniformizers _ _ ?_ π ?_ ρ hρ
  · rw [Valuation.isEquiv_iff_valuationSubring, place_valuation_valuationSubring_eq_ring,
      ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  · have hne : v.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
    rw [← WithZero.exp_log hne, WithZero.exp_inj]
    rw [Place.ord] at hπ
    omega
private theorem ofHeightOneSpectrum_ord_eq_count {k K B : Type} [Field k] [Field K] [Algebra k K]
    [IsFunctionField k K] [CommRing B] [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K]
    (hk : ∀ c : k, algebraMap k K c ∈ (algebraMap B K).range) (P : HeightOneSpectrum B)
    (b : B) (hb : b ≠ 0) :
    (Place.ofHeightOneSpectrum B hk P).ord (algebraMap B K b) =
      ((Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {b})).factors : ℤ) := by
  rw [Place.ord, ofHeightOneSpectrum_valuation_eq, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ hb, WithZero.log_exp, neg_neg]
private theorem length_quotient_eq_sum_count_mul_inertiaDeg {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsDedekindDomain B] [Algebra A B] [Module.Finite A B] [Fintype (HeightOneSpectrum B)]
    (I : Ideal B) (hI : I ≠ ⊥) :
    Module.length A (B ⧸ I) = ∑ P : HeightOneSpectrum B,
      (((Associates.mk P.asIdeal).count (Associates.mk I).factors * P.asIdeal.inertiaDeg A : ℕ) : ℕ∞) := by
  classical
  let e : HeightOneSpectrum B → ℕ := fun P => (Associates.mk P.asIdeal).count (Associates.mk I).factors
  have hprod : ∏ P, P.asIdeal ^ e P = I := by
    have h := Ideal.finprod_heightOneSpectrum_factorization hI
    rw [finprod_eq_prod_of_fintype] at h
    exact h
  let φ := HeightOneSpectrum.quotientEquivPiOfProdEq I (fun P => P) e (fun _ _ h => h) hprod
  let ψ : (B ⧸ I) ≃ₗ[A] (∀ P : HeightOneSpectrum B, B ⧸ P.asIdeal ^ e P) :=
    { φ.toAddEquiv with
      map_smul' := by
        intro a x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  rw [ψ.length_eq, Module.length_pi_of_fintype]
  push_cast
  refine Finset.sum_congr rfl (fun P _ => ?_)
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  rw [length_quotient_pow_eq_mul_inertiaDeg P.asIdeal P.ne_bot]
private theorem length_quotient_span_eq_of_finite_length_coker {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] (hAB : Function.Injective (algebraMap A B)) (f : A)
    (hf : algebraMap A B f ≠ 0)
    (hfin : Module.length A (B ⧸ LinearMap.range (Algebra.linearMap A B)) ≠ ⊤) :
    Module.length A (A ⧸ Ideal.span {f}) =
      Module.length A (B ⧸ Ideal.span {algebraMap A B f}) := by
  set g := algebraMap A B f with hg
  set R : Submodule A B := LinearMap.range (Algebra.linearMap A B) with hR
  set fR : Submodule A B := Submodule.span A {g} with hfR
  have hfRR : fR ≤ R := by
    rw [hfR, Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨f, rfl⟩
  let φ1 : (A ⧸ Ideal.span {f}) →ₗ[A] (B ⧸ fR) :=
    Submodule.mapQ (Ideal.span {f}) fR (Algebra.linearMap A B) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp only [Submodule.mem_comap, Algebra.linearMap_apply]
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [map_mul, Algebra.smul_def]⟩)
  let ψ1 : (B ⧸ fR) →ₗ[A] (B ⧸ R) := Submodule.factor hfRR
  have h1inj : Function.Injective φ1 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk (algebraMap A B a) : B ⧸ fR) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hx
    obtain ⟨c, hc⟩ := hx
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
    refine ⟨c, hAB ?_⟩
    rw [map_mul, ← hc, Algebra.smul_def]
  have h1sur : Function.Surjective ψ1 := Submodule.factor_surjective hfRR
  have h1ex : Function.Exact φ1 ψ1 := by
    intro y
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hy
      change (Submodule.Quotient.mk b : B ⧸ R) = 0 at hy
      rw [Submodule.Quotient.mk_eq_zero] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨Submodule.Quotient.mk a, rfl⟩
    · rintro ⟨x, hx⟩
      rw [← hx]
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (Submodule.Quotient.mk (algebraMap A B a) : B ⧸ R) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨a, rfl⟩
  let φ2 : (B ⧸ R) →ₗ[A] (B ⧸ fR) :=
    Submodule.mapQ R fR (LinearMap.mulLeft A g) (by
      rintro _ ⟨a, rfl⟩
      simp only [Submodule.mem_comap, LinearMap.mulLeft_apply, Algebra.linearMap_apply]
      rw [Submodule.mem_span_singleton]
      exact ⟨a, by rw [Algebra.smul_def, mul_comm]⟩)
  let ψ2 : (B ⧸ fR) →ₗ[A] (B ⧸ Ideal.span {g}) :=
    fR.liftQ (Ideal.Quotient.mkₐ A (Ideal.span {g})).toLinearMap (by
      rw [hfR, Submodule.span_le, Set.singleton_subset_iff]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g))
  have h2inj : Function.Injective φ2 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk (g * b) : B ⧸ fR) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hx
    obtain ⟨c, hc⟩ := hx
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def] at hc
    apply mul_left_cancel₀ hf
    rw [Algebra.linearMap_apply, ← hc, mul_comm]
  have h2sur : Function.Surjective ψ2 := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Submodule.Quotient.mk b, rfl⟩
  have h2ex : Function.Exact φ2 ψ2 := by
    intro y
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hy
      change Ideal.Quotient.mk (Ideal.span {g}) b = 0 at hy
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hy
      obtain ⟨x, rfl⟩ := hy
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      change (Submodule.Quotient.mk (g * x) : B ⧸ fR) = Submodule.Quotient.mk (x * g)
      rw [mul_comm]
    · rintro ⟨x, hx⟩
      rw [← hx]
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Ideal.Quotient.mk (Ideal.span {g}) (g * b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right b _ (Ideal.mem_span_singleton_self g)
  have e1 := Module.length_eq_add_of_exact φ1 ψ1 h1inj h1sur h1ex
  have e2 := Module.length_eq_add_of_exact φ2 ψ2 h2inj h2sur h2ex
  have e3 : Module.length A (B ⧸ R) + Module.length A (A ⧸ Ideal.span {f}) =
      Module.length A (B ⧸ R) + Module.length A (B ⧸ Ideal.span {g}) := by
    rw [add_comm, ← e1, e2]
  exact WithTop.add_left_cancel hfin e3
private theorem algebraMap_mem_place_ring_of_isIntegral {k K A B : Type} [Field k] [Field K] [Algebra k K]
    [IsFunctionField k K] [CommRing A] [Algebra A K] [CommRing B] [Algebra A B] [Algebra B K]
    [IsScalarTower A B K] [Algebra.IsIntegral A B] (v : Place k K)
    (hA : ∀ a : A, algebraMap A K a ∈ v.ring) (b : B) :
    algebraMap B K b ∈ v.ring := by
  obtain ⟨p, hp, hpe⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  let ψ : A →+* v.ring := (algebraMap A K).codRestrict v.ring hA
  have hint : IsIntegral v.ring (algebraMap B K b) := by
    refine ⟨p.map ψ, hp.map ψ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap v.ring K).comp ψ = (algebraMap B K).comp (algebraMap A B) := by
      ext a
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    rw [hc, ← Polynomial.hom_eval₂, hpe, map_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2
end PositivityTheory.HtPt.Plen
end

set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing IsDedekindDomain GroundTheory.Heights₂.Heights
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
namespace PositivityTheory.HtPt.Plen
theorem _root_.solution (A B : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra A K]
    [IsScalarTower k A K] [IsLocalRing A] [IsNoetherianRing A] [IsFractionRing A K]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    [IsFractionRing B K] [Algebra k B] [IsScalarTower k A B] [IsScalarTower k B K]
    [Module.Finite A B] (hA : ¬ IsField A) (f : A) (hf : f ≠ 0) :
    (((Module.length A (A ⧸ Ideal.span {f})).toNat * Module.finrank k (ResidueField A) : ℕ) : ℤ) =
      ∑ᶠ v ∈ {v : Place k K | (∀ a : A, v.valuation (algebraMap A K a) ≤ 1) ∧
        ∀ a ∈ maximalIdeal A, v.valuation (algebraMap A K a) < 1},
        (v.deg : ℤ) * v.ord (algebraMap A K f) := by
  classical
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hBK : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
  have hAB : Function.Injective (algebraMap A B) := by
    intro x y h
    apply hAK
    rw [IsScalarTower.algebraMap_apply A B K x, IsScalarTower.algebraMap_apply A B K y, h]
  have hk : ∀ c : k, algebraMap k K c ∈ (algebraMap B K).range :=
    fun c => ⟨algebraMap k B c, (IsScalarTower.algebraMap_apply k B K c).symm⟩
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hg0 : algebraMap A B f ≠ 0 := fun h => hf (hAB (by rw [h, map_zero]))
  have hm : maximalIdeal A ≠ ⊥ := fun h => hA ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h)
  obtain ⟨a0, ha0m, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hover : ∀ P : HeightOneSpectrum B,
      P.asIdeal.comap (algebraMap A B) = maximalIdeal A := by
    intro P
    haveI := P.isMaximal
    exact IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A P.asIdeal)
  have hfinH : Finite (HeightOneSpectrum B) := by
    have h0 : Ideal.span {algebraMap A B a0} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact fun h => ha0 (hAB (by rw [h, map_zero]))
    refine Set.finite_univ_iff.mp ((Ideal.finite_factors h0).subset ?_)
    intro P _
    show P.asIdeal ∣ Ideal.span {algebraMap A B a0}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    have h1 : a0 ∈ P.asIdeal.comap (algebraMap A B) := by
      rw [hover P]
      exact ha0m
    exact h1
  haveI : Fintype (HeightOneSpectrum B) := Fintype.ofFinite _
  have hlenfin : ∀ I : Ideal B, I ≠ ⊥ → Module.length A (B ⧸ I) ≠ ⊤ := by
    intro I hI
    rw [length_quotient_eq_sum_count_mul_inertiaDeg I hI, ← Nat.cast_sum]
    exact ENat.coe_ne_top _
  have hfin : Module.length A (B ⧸ LinearMap.range (Algebra.linearMap A B)) ≠ ⊤ := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
    obtain ⟨⟨c, hc⟩, hcint⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
        (s.image (algebraMap B K))
    have hc0 : algebraMap A B c ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero hc (hAB (by rw [h, map_zero]))
    have hcond : (⊤ : Submodule A B) ≤ (LinearMap.range (Algebra.linearMap A B)).comap
        (LinearMap.mulLeft A (algebraMap A B c)) := by
      rw [← hs, Submodule.span_le]
      intro b hb
      obtain ⟨a, ha⟩ := hcint (algebraMap B K b) (Finset.mem_image_of_mem _ hb)
      refine ⟨a, hBK ?_⟩
      simp only [Algebra.linearMap_apply, LinearMap.mulLeft_apply]
      rw [← IsScalarTower.algebraMap_apply, ha]
      change c • algebraMap B K b = _
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    have hle : (Ideal.span {algebraMap A B c}).restrictScalars A ≤
        LinearMap.range (Algebra.linearMap A B) := by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [mul_comm]
      exact hcond Submodule.mem_top
    let q : (B ⧸ Ideal.span {algebraMap A B c}) →ₗ[A]
        (B ⧸ LinearMap.range (Algebra.linearMap A B)) :=
      (Submodule.factor hle).comp
        (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {algebraMap A B c})).symm.toLinearMap
    have hq : Function.Surjective q :=
      (Submodule.factor_surjective hle).comp (LinearEquiv.surjective _)
    have hspan : Ideal.span {algebraMap A B c} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hc0
    exact ne_top_of_le_ne_top (hlenfin _ hspan) (Module.length_le_of_surjective q hq)
  have hX := length_quotient_span_eq_of_finite_length_coker hAB f hg0 hfin
  have hspan : Ideal.span {algebraMap A B f} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hg0
  have hY := length_quotient_eq_sum_count_mul_inertiaDeg (A := A) (Ideal.span {algebraMap A B f}) hspan
  rw [hX, hY, ← Nat.cast_sum, ENat.toNat_coe]
  set φ : HeightOneSpectrum B → Place k K := fun P => Place.ofHeightOneSpectrum B hk P with hφ
  have hφinj : Function.Injective φ := by
    have key : ∀ (v w : Place k K) (hv : ∀ b : B, algebraMap B K b ∈ v.ring)
        (hw : ∀ b : B, algebraMap B K b ∈ w.ring), v = w →
          Place.center B v hv = Place.center B w hw := by
      rintro v w hv hw rfl
      rfl
    intro P Q h
    rw [← Place.center_ofHeightOneSpectrum B hk P, ← Place.center_ofHeightOneSpectrum B hk Q]
    exact key _ _ _ _ h
  have hS : {v : Place k K | (∀ a : A, v.valuation (algebraMap A K a) ≤ 1) ∧
      ∀ a ∈ maximalIdeal A, v.valuation (algebraMap A K a) < 1} = Set.range φ := by
    ext v
    constructor
    · rintro ⟨h1, _⟩
      have hA' : ∀ a : A, algebraMap A K a ∈ v.ring := by
        intro a
        rw [← place_valuation_valuationSubring_eq_ring v]
        exact h1 a
      have hB' : ∀ b : B, algebraMap B K b ∈ v.ring := algebraMap_mem_place_ring_of_isIntegral v hA'
      exact ⟨Place.center B v hB', Place.ofHeightOneSpectrum_center B hk v hB'⟩
    · rintro ⟨P, rfl⟩
      refine ⟨fun a => ?_, fun a ha => ?_⟩
      · simp only [φ]
        rw [ofHeightOneSpectrum_valuation_eq, IsScalarTower.algebraMap_apply A B K]
        exact HeightOneSpectrum.valuation_le_one _ _
      · simp only [φ]
        rw [ofHeightOneSpectrum_valuation_eq, IsScalarTower.algebraMap_apply A B K,
          HeightOneSpectrum.valuation_lt_one_iff_mem]
        have h2 : a ∈ P.asIdeal.comap (algebraMap A B) := by
          rw [hover P]
          exact ha
        exact h2
  rw [hS, finsum_mem_range hφinj, finsum_eq_sum_of_fintype]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  simp only [φ]
  haveI := P.isMaximal
  rw [deg_ofHeightOneSpectrum B hk P, IsScalarTower.algebraMap_apply A B K f,
    ofHeightOneSpectrum_ord_eq_count hk P _ hg0, ← inertiaDeg_mul k A B P.asIdeal]
  push_cast
  ring
end PositivityTheory.HtPt.Plen
