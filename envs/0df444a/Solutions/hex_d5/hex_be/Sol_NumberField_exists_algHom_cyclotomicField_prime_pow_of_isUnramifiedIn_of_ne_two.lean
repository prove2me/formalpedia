-- Prove2me | solution 1 for NumberField.exists_algHom_cyclotomicField_prime_pow_of_isUnramifiedIn_of_ne_two
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T02:13:13.380111+00:00
-- url     : https://prove2.me/submissions/a41fb4d1-4733-4c61-9258-ff2107831bf7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_f5.hex_df.Thm_NumberField_isCyclic_algEquiv_of_isUnramifiedIn_of_ne_two
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped TensorProduct

namespace NFUS

theorem G {A0 A1 L : Type*} [CommRing A0] [CommRing A1] [Field L] [IsDomain A0] [IsDomain A1]
    [Algebra A0 A1] [Algebra A1 L] [Algebra A0 L] [IsScalarTower A0 A1 L] [CharZero L]
    [IsFractionRing A0 L] [Module.Finite ℤ A1] [Module.Finite ℤ A0]
    (hinj : Function.Injective (algebraMap A1 L))
    (q1 : Ideal A1) [q1.IsPrime] (hq1 : q1 ≠ ⊥)
    [Algebra.IsUnramifiedAt ℤ (q1.comap (algebraMap A0 A1))] :
    Algebra.IsUnramifiedAt ℤ q1 := by
  set q0 : Ideal A0 := q1.comap (algebraMap A0 A1) with hq0
  have hA01 : Function.Injective (algebraMap A0 A1) := by
    intro a b h
    apply IsFractionRing.injective A0 L
    rw [IsScalarTower.algebraMap_apply A0 A1 L, IsScalarTower.algebraMap_apply A0 A1 L b, h]
  have hZA1 : Function.Injective (algebraMap ℤ A1) := by
    intro a b h
    have : algebraMap ℤ L a = algebraMap ℤ L b := by
      rw [IsScalarTower.algebraMap_apply ℤ A1 L, IsScalarTower.algebraMap_apply ℤ A1 L b, h]
    simpa using this
  have hZA0 : Function.Injective (algebraMap ℤ A0) := by
    intro a b h
    apply hZA1
    rw [IsScalarTower.algebraMap_apply ℤ A0 A1, IsScalarTower.algebraMap_apply ℤ A0 A1 b, h]
  have hp1 : q1.comap (algebraMap ℤ A1) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq1
    have : Algebra.IsIntegral ℤ A1 := Algebra.IsIntegral.of_finite ℤ A1
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  have hq0ne : q0 ≠ ⊥ := by
    intro h
    apply hp1
    have : q1.comap (algebraMap ℤ A1) = q0.comap (algebraMap ℤ A0) := by
      rw [hq0, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    rw [this, h]; exact Ideal.comap_bot_of_injective _ hZA0
  set p : Ideal ℤ := q0.under ℤ with hp
  have hpne : p ≠ ⊥ := by
    intro h
    apply hp1
    have : q1.comap (algebraMap ℤ A1) = p := by
      rw [hp, hq0, Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    rw [this, h]
  have hpprime : p.IsPrime := inferInstance
  let R0 := Localization.AtPrime q0
  have hnoeth : IsNoetherianRing A0 := Algebra.FiniteType.isNoetherianRing ℤ A0
  let := Localization.AtPrime.algebraOfLiesOver p q0
  have hmap : p.map (algebraMap ℤ R0) = IsLocalRing.maximalIdeal R0 :=
    ((Algebra.isUnramifiedAt_iff_map_eq ℤ p q0).mp inferInstance).2
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal p).principal
  have hgne : g ≠ 0 := by
    rintro rfl
    apply hpne; rw [hg]; simp
  have hprin : (IsLocalRing.maximalIdeal R0).IsPrincipal := by
    rw [← hmap, hg, Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have hnf : ¬ IsField R0 := by
    intro hf
    have h0 : IsLocalRing.maximalIdeal R0 = ⊥ := (IsLocalRing.isField_iff_maximalIdeal_eq).mp hf
    rw [← hmap, hg, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot] at h0
    have : Function.Injective (algebraMap ℤ R0) := by
      rw [IsScalarTower.algebraMap_eq ℤ A0 R0]
      exact (IsLocalization.injective R0 (Ideal.primeCompl_le_nonZeroDivisors q0)).comp hZA0
    exact hgne (this (by simpa using h0))
  have hIC : IsIntegrallyClosed R0 :=
    by
    have h := IsDiscreteValuationRing.TFAE R0 hnf
    have h2 := h.out 4 3
    exact (h2.mp hprin).1
  have hne : ∀ y : q0.primeCompl, algebraMap A0 L (y : A0) ≠ 0 := by
    intro y h
    have : (y : A0) = 0 := (IsFractionRing.injective A0 L) (by rw [h, map_zero])
    exact y.2 (by rw [this]; exact q0.zero_mem)
  let gL : R0 →+* L := IsLocalization.lift (M := q0.primeCompl) (g := algebraMap A0 L)
    (fun y => (IsUnit.mk0 _ (hne y)))
  letI : Algebra R0 L := gL.toAlgebra
  have : IsScalarTower A0 R0 L := IsScalarTower.of_algebraMap_eq' (by
    rw [RingHom.algebraMap_toAlgebra]; exact (IsLocalization.lift_comp _).symm)
  have : IsScalarTower ℤ R0 L := AddCommGroup.intIsScalarTower
  have : IsFractionRing R0 L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q0.primeCompl R0 L
  have hC : ∀ x ∈ q1, ∃ S : A0, S ∉ q0 ∧ ∃ c : A0,
      algebraMap A0 A1 S * x = algebraMap ℤ A1 g * algebraMap A0 A1 c := by
    intro x hx
    have hint : IsIntegral R0 (algebraMap A1 L x) := by
      have h0 : Algebra.IsIntegral ℤ A1 := Algebra.IsIntegral.of_finite ℤ A1
      have h1 : Algebra.IsIntegral A0 A1 := Algebra.IsIntegral.tower_top ℤ
      exact ((Algebra.IsIntegral.isIntegral (R := A0) x).map (IsScalarTower.toAlgHom A0 A1 L)).tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj q0.primeCompl y
    simp only at hat
    have h1 : algebraMap A1 L x * algebraMap A0 L (t : A0) = algebraMap A0 L a := by
      have := congrArg (algebraMap R0 L) hat
      rw [map_mul, hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
      exact this
    have h2 : x * algebraMap A0 A1 (t : A0) = algebraMap A0 A1 a := by
      apply hinj
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact h1
    have haq : a ∈ q0 := by
      show algebraMap A0 A1 a ∈ q1
      rw [← h2]; exact q1.mul_mem_right _ hx
    have h3 : algebraMap A0 R0 a ∈ IsLocalRing.maximalIdeal R0 :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q0 a).mpr haq
    rw [← hmap, hg, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at h3
    obtain ⟨r, hr⟩ := h3
    obtain ⟨⟨c', t'⟩, hct⟩ := IsLocalization.surj q0.primeCompl r
    simp only at hct
    have h4 : algebraMap A0 R0 (c' * algebraMap ℤ A0 g) = algebraMap A0 R0 ((t' : A0) * a) := by
      rw [map_mul, map_mul, ← hct, ← hr, ← IsScalarTower.algebraMap_apply]
      ring
    obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q0.primeCompl R0).mp h4
    refine ⟨(u : A0) * t' * t, ?_, (u : A0) * c', ?_⟩
    · exact (u * t' * t).2
    · calc algebraMap A0 A1 ((u : A0) * t' * t) * x
          = algebraMap A0 A1 ((u : A0) * t') * (x * algebraMap A0 A1 (t : A0)) := by
            simp only [map_mul]; ring
        _ = algebraMap A0 A1 ((u : A0) * (t' * a)) := by
            rw [h2]; simp only [map_mul]; ring
        _ = algebraMap A0 A1 ((u : A0) * (c' * algebraMap ℤ A0 g)) := by rw [hu]
        _ = algebraMap ℤ A1 g * algebraMap A0 A1 ((u : A0) * c') := by
            rw [IsScalarTower.algebraMap_apply ℤ A0 A1]
            simp only [map_mul]; ring
  have hp1p : q1.under ℤ = p := by
    rw [hp, hq0, Ideal.under, Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  let R1 := Localization.AtPrime q1
  let := Localization.AtPrime.algebraOfLiesOver (q1.under ℤ) q1
  rw [Algebra.isUnramifiedAt_iff_map_eq ℤ (q1.under ℤ) q1]
  constructor
  · have hmax : (q1.under ℤ).IsMaximal := Ideal.IsPrime.isMaximal inferInstance (by rw [hp1p]; exact hpne)
    have hq : Finite (ℤ ⧸ q1.under ℤ) :=
      Ideal.finiteQuotientOfFreeOfNeBot (q1.under ℤ) (by rw [hp1p]; exact hpne)
    have hfin : Finite (q1.under ℤ).ResidueField := inferInstance
    have hmf : Module.Finite (q1.under ℤ).ResidueField q1.ResidueField := inferInstance
    have : Algebra.IsAlgebraic (q1.under ℤ).ResidueField q1.ResidueField := inferInstance
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      show algebraMap ℤ R1 z ∈ IsLocalRing.maximalIdeal R1
      rw [IsScalarTower.algebraMap_apply ℤ A1 R1]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R1 q1 _).mpr hz
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q1), Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨S, hS, c, hSc⟩ := hC x hx
      have hgp : g ∈ q1.under ℤ := by
        rw [hp1p, hg]; exact Ideal.mem_span_singleton_self g
      have hS1 : algebraMap A0 A1 S ∉ q1 := hS
      have hu : IsUnit (algebraMap A1 R1 (algebraMap A0 A1 S)) :=
        IsLocalization.map_units R1 (⟨_, hS1⟩ : q1.primeCompl)
      have hmem : algebraMap A1 R1 (algebraMap A0 A1 S) * algebraMap A1 R1 x ∈
          (q1.under ℤ).map (algebraMap ℤ R1) := by
        rw [← map_mul, hSc, map_mul, ← IsScalarTower.algebraMap_apply]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hgp)
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp hmem


theorem local_step {O : Type*} [CommRing O] [Module.Finite ℤ O] (ℓ : ℕ) (hℓ : ℓ.Prime)
    (M : Ideal O) [M.IsPrime] [M.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Algebra.IsUnramifiedAt ℤ M] (x : O) (hx : x ∈ M) :
    ∃ s : O, s ∉ M ∧ s * x ∈ (Ideal.span {(ℓ : ℤ)}).map (algebraMap ℤ O) := by
  have hp : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ)
  set p : Ideal ℤ := Ideal.span {(ℓ : ℤ)} with hpdef
  have hunder : M.under ℤ = p := (Ideal.LiesOver.over (p := p) (P := M)).symm
  let R := Localization.AtPrime M
  let := Localization.AtPrime.algebraOfLiesOver (M.under ℤ) M
  have hmap : (M.under ℤ).map (algebraMap ℤ R) = IsLocalRing.maximalIdeal R :=
    ((Algebra.isUnramifiedAt_iff_map_eq ℤ (M.under ℤ) M).mp inferInstance).2
  have h3 : algebraMap O R x ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R M x).mpr hx
  rw [← hmap, hunder, hpdef, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at h3
  obtain ⟨r, hr⟩ := h3
  obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj M.primeCompl r
  simp only at hat
  have h4 : algebraMap O R (a * algebraMap ℤ O (ℓ : ℤ)) = algebraMap O R ((t : O) * x) := by
    rw [map_mul, map_mul, ← hat, ← hr, ← IsScalarTower.algebraMap_apply]
    ring
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M.primeCompl R).mp h4
  refine ⟨(u : O) * t, (u * t).2, ?_⟩
  have : (u : O) * t * x = (u : O) * a * algebraMap ℤ O (ℓ : ℤ) := by
    rw [mul_assoc, ← hu]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))

theorem fu_of_finite_reduced (F R : Type*) [Field F] [PerfectField F] [CommRing R] [Algebra F R]
    [Module.Finite F R] [IsReduced R] : Algebra.FormallyUnramified F R := by
  have : IsArtinianRing R := isArtinian_of_tower F inferInstance
  have e := (IsArtinianRing.equivPi R).restrictScalars F
  haveI : Finite (MaximalSpectrum R) := inferInstance
  haveI : ∀ I : MaximalSpectrum R, Algebra.FormallyUnramified F (R ⧸ I.asIdeal) := by
    intro I
    haveI := I.isMaximal
    letI : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    haveI : Module.Finite F (R ⧸ I.asIdeal) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ F I.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
    haveI : Algebra.IsAlgebraic F (R ⧸ I.asIdeal) := inferInstance
    haveI : Algebra.IsSeparable F (R ⧸ I.asIdeal) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact Algebra.FormallyUnramified.of_isSeparable F _
  exact Algebra.FormallyUnramified.of_equiv e.symm


theorem fu_quot {O : Type*} [CommRing O] [IsDomain O] [CharZero O] [Module.Finite ℤ O]
    [Module.Free ℤ O] (ℓ : ℕ) (hℓ : ℓ.Prime)
    (h : Algebra.IsUnramifiedIn O (Ideal.span {(ℓ : ℤ)})) :
    Algebra.FormallyUnramified ℤ (O ⧸ (Ideal.span {(ℓ : ℤ)}).map (algebraMap ℤ O)) := by
  have hp : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ)
  set p : Ideal ℤ := Ideal.span {(ℓ : ℤ)} with hpdef
  have hpne : p ≠ ⊥ := by
    rw [hpdef, Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.ne_zero
  have hpmax : p.IsMaximal := Ideal.IsPrime.isMaximal hp hpne
  set I : Ideal O := p.map (algebraMap ℤ O) with hI
  have hIne : I ≠ ⊥ := by
    intro h0
    have : algebraMap ℤ O (ℓ : ℤ) ∈ I := Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    have h1 : ((ℓ : ℤ) : O) = 0 := by simpa using this
    have : (ℓ : O) = 0 := by exact_mod_cast h1
    exact hℓ.ne_zero (by exact_mod_cast this)
  haveI : Finite (O ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hIne
  have hrad : I.IsRadical := by
    intro x ⟨n, hn⟩
    by_contra hxI
    let J : Ideal O :=
      { carrier := {s | s * x ∈ I}
        add_mem' := fun {a b} ha hb => by
          show (a + b) * x ∈ I
          rw [add_mul]; exact I.add_mem ha hb
        zero_mem' := by show (0 : O) * x ∈ I; rw [zero_mul]; exact I.zero_mem
        smul_mem' := fun c a ha => by
          show c • a * x ∈ I
          rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left c ha }
    have hJ : J ≠ ⊤ := fun h => hxI (by
      have : (1 : O) ∈ J := h ▸ Submodule.mem_top
      simpa [J] using this)
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
    haveI := hM.isPrime
    have hIM : I ≤ M := fun s hs => hJM (show s * x ∈ I from I.mul_mem_right _ hs)
    have hxM : x ∈ M := hM.isPrime.mem_of_pow_mem n (hIM hn)
    haveI hlo : M.LiesOver p := ⟨(hpmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.map_le_iff_le_comap.mp hIM))⟩
    haveI : Algebra.IsUnramifiedAt ℤ M := h M inferInstance hlo
    obtain ⟨s, hsM, hsI⟩ := local_step ℓ hℓ M x hxM
    exact hsM (hJM hsI)
  haveI : IsReduced (O ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hrad
  letI : Field (ℤ ⧸ p) := Ideal.Quotient.field p
  haveI : Finite (ℤ ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot p hpne
  haveI : Module.Finite (ℤ ⧸ p) (O ⧸ I) := Module.Finite.of_finite
  haveI : Algebra.FormallyUnramified (ℤ ⧸ p) (O ⧸ I) := fu_of_finite_reduced _ _
  exact Algebra.FormallyUnramified.comp ℤ (ℤ ⧸ p) (O ⧸ I)



theorem core {B0 : Type*} [CommRing B0] [IsDomain B0] [CharZero B0] [Module.Finite ℤ B0]
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hFU : Algebra.FormallyUnramified ℤ (B0 ⧸ (Ideal.span {(ℓ : ℤ)}).map (algebraMap ℤ B0)))
    (q0 : Ideal B0) [q0.IsPrime] (hq : ((ℓ : ℤ) : B0) ∈ q0) :
    Algebra.IsUnramifiedAt ℤ q0 := by
  have hp : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ)
  set p : Ideal ℤ := Ideal.span {(ℓ : ℤ)} with hpdef
  have hpne : p ≠ ⊥ := by
    rw [hpdef, Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.ne_zero
  have hpmax : p.IsMaximal := Ideal.IsPrime.isMaximal hp hpne
  set I0 : Ideal B0 := p.map (algebraMap ℤ B0) with hI0
  have hI0q : I0 ≤ q0 := by
    rw [hI0, hpdef, Ideal.map_span, Set.image_singleton, Ideal.span_le]
    simpa using hq
  have hunder : q0.under ℤ = p := by
    refine (hpmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.map_le_iff_le_comap.mp hI0q)).symm
  haveI hlo : q0.LiesOver p := ⟨hunder.symm⟩
  let R0 := Localization.AtPrime q0
  let := Localization.AtPrime.algebraOfLiesOver p q0
  have key : ∀ x ∈ q0, ∃ s : B0, s ∉ q0 ∧ s * x ∈ I0 := by
    intro x hx
    letI : Field (ℤ ⧸ p) := Ideal.Quotient.field p
    haveI hq : Finite (ℤ ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot p hpne
    haveI hFU' : Algebra.FormallyUnramified (ℤ ⧸ p) (B0 ⧸ I0) :=
      Algebra.FormallyUnramified.of_restrictScalars ℤ (ℤ ⧸ p) (B0 ⧸ I0)
    have hker : RingHom.ker (Ideal.Quotient.mk I0) ≤ q0 := by rw [Ideal.mk_ker]; exact hI0q
    haveI hqb : (q0.map (Ideal.Quotient.mk I0)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    let S := Localization.AtPrime (q0.map (Ideal.Quotient.mk I0))
    haveI : Algebra.FormallyUnramified (ℤ ⧸ p) S := inferInstance
    haveI : Module.Finite ℤ (B0 ⧸ I0) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℤ I0).toLinearMap Ideal.Quotient.mk_surjective
    haveI : Module.Finite (ℤ ⧸ p) (B0 ⧸ I0) := Module.Finite.of_restrictScalars_finite ℤ _ _
    haveI : Algebra.EssFiniteType (ℤ ⧸ p) S :=
      Algebra.EssFiniteType.comp (ℤ ⧸ p) (B0 ⧸ I0) S
    have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := ℤ ⧸ p) (S := S)
    rw [IsLocalRing.maximalIdeal_eq_bot (R := ℤ ⧸ p), Ideal.map_bot] at hm
    have hx' : algebraMap (B0 ⧸ I0) S (Ideal.Quotient.mk I0 x) ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff S _ _).mpr (Ideal.mem_map_of_mem _ hx)
    rw [← hm, Ideal.mem_bot] at hx'
    obtain ⟨⟨m, hm'⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff
      (q0.map (Ideal.Quotient.mk I0)).primeCompl S _).mp hx'
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective m
    refine ⟨s, fun hs => hm' (Ideal.mem_map_of_mem _ hs), ?_⟩
    have : Ideal.Quotient.mk I0 (s * x) = 0 := by
      rw [map_mul]; exact hm0
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  rw [Algebra.isUnramifiedAt_iff_map_eq ℤ p q0]
  constructor
  · letI : Field (ℤ ⧸ p) := Ideal.Quotient.field p
    have hq0ne : q0 ≠ ⊥ := by
      intro h; rw [h] at hI0q
      have : ((ℓ : ℤ) : B0) ∈ I0 := by
        rw [hI0, hpdef]; exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
      have h0 : ((ℓ : ℤ) : B0) = 0 := by simpa using (hI0q this)
      have : (ℓ : B0) = 0 := by exact_mod_cast h0
      exact hℓ.ne_zero (by exact_mod_cast this)
    have hq : Finite (ℤ ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot p hpne
    have hfin : Finite p.ResidueField := inferInstance
    have hmf : Module.Finite p.ResidueField q0.ResidueField := inferInstance
    have : Algebra.IsAlgebraic p.ResidueField q0.ResidueField := inferInstance
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      show algebraMap ℤ R0 z ∈ IsLocalRing.maximalIdeal R0
      rw [IsScalarTower.algebraMap_apply ℤ B0 R0]
      refine (IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q0 _).mpr ?_
      exact hI0q (Ideal.mem_map_of_mem _ hz)
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q0), Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨s, hs, hsx⟩ := key x hx
      have hu : IsUnit (algebraMap B0 R0 s) := IsLocalization.map_units R0 (⟨s, hs⟩ : q0.primeCompl)
      have hmem : algebraMap B0 R0 s * algebraMap B0 R0 x ∈ p.map (algebraMap ℤ R0) := by
        rw [← map_mul]
        have := Ideal.mem_map_of_mem (algebraMap B0 R0) hsx
        rw [hI0, Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this
        exact this
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp hmem


theorem fu_tensor (R1 R2 : Type*) [CommRing R1] [CommRing R2]
    [Algebra.FormallyUnramified ℤ R1] [Algebra.FormallyUnramified ℤ R2] :
    Algebra.FormallyUnramified ℤ (R2 ⊗[ℤ] R1) := by
  haveI : Algebra.FormallyUnramified R2 (R2 ⊗[ℤ] R1) := inferInstance
  exact Algebra.FormallyUnramified.comp ℤ R2 _


set_option maxHeartbeats 1600000 in
theorem child1 {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (E₁ E₂ : IntermediateField ℚ Ω) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (h₁ : Algebra.IsUnramifiedIn (𝓞 E₁) (Ideal.span {(ℓ : ℤ)}))
    (h₂ : Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(ℓ : ℤ)}))
    (B : Subalgebra ℤ (𝓞 ↥(E₁ ⊔ E₂)))
    (hB : ∀ x : 𝓞 ↥(E₁ ⊔ E₂), ((x : ↥(E₁ ⊔ E₂)) : Ω) ∈ E₁ ∨ ((x : ↥(E₁ ⊔ E₂)) : Ω) ∈ E₂ → x ∈ B)
    (q : Ideal B) [q.IsPrime] (hq : ((ℓ : ℤ) : ↥B) ∈ q) :
    Algebra.IsUnramifiedAt ℤ q := by
  haveI : NumberField E₁ := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ E₁› using 2; apply Subsingleton.elim)
  haveI : NumberField E₂ := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ E₂› using 2; apply Subsingleton.elim)
  haveI : FiniteDimensional ℚ ↥(E₁ ⊔ E₂) := inferInstance
  haveI : NumberField ↥(E₁ ⊔ E₂) := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ ↥(E₁ ⊔ E₂)› using 2; apply Subsingleton.elim)
  let φ1 : 𝓞 E₁ →+* 𝓞 ↥(E₁ ⊔ E₂) :=
    RingOfIntegers.mapRingHom (RingHomClass.toRingHom (IntermediateField.inclusion (le_sup_left : E₁ ≤ E₁ ⊔ E₂)))
  let φ2 : 𝓞 E₂ →+* 𝓞 ↥(E₁ ⊔ E₂) :=
    RingOfIntegers.mapRingHom (RingHomClass.toRingHom (IntermediateField.inclusion (le_sup_right : E₂ ≤ E₁ ⊔ E₂)))
  let B0 : Subalgebra ℤ (𝓞 ↥(E₁ ⊔ E₂)) := Algebra.adjoin ℤ (Set.range φ1 ∪ Set.range φ2)
  have hB0B : B0 ≤ B := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨o, rfl⟩
      exact hB _ (Or.inl (o : ↥E₁).2)
    · rintro _ ⟨o, rfl⟩
      exact hB _ (Or.inr (o : ↥E₂).2)
  have hfrac : ∀ x : ↥(E₁ ⊔ E₂), ∃ a b : B0, (b : 𝓞 ↥(E₁ ⊔ E₂)) ≠ 0 ∧
      x * (((b : 𝓞 ↥(E₁ ⊔ E₂)) : ↥(E₁ ⊔ E₂))) = (((a : 𝓞 ↥(E₁ ⊔ E₂)) : ↥(E₁ ⊔ E₂))) := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
    let c : B0 →+* Ω := (algebraMap ↥(E₁ ⊔ E₂) Ω).comp ((algebraMap (𝓞 ↥(E₁ ⊔ E₂)) ↥(E₁ ⊔ E₂)).comp
      B0.val.toRingHom)
    have hc0 : ∀ b : B0, c b = 0 → (b : 𝓞 ↥(E₁ ⊔ E₂)) = 0 := by
      intro b hb
      have h1 : algebraMap ↥(E₁ ⊔ E₂) Ω (((b : 𝓞 ↥(E₁ ⊔ E₂)) : ↥(E₁ ⊔ E₂))) = 0 := hb
      have h2 : (((b : 𝓞 ↥(E₁ ⊔ E₂)) : ↥(E₁ ⊔ E₂))) = 0 := by
        simpa using h1
      exact_mod_cast h2
    let F : Subfield Ω :=
      { carrier := {y | ∃ a b : B0, c b ≠ 0 ∧ y * c b = c a}
        mul_mem' := by
          rintro y y' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
          refine ⟨a * a', b * b', ?_, ?_⟩
          · rw [map_mul]; exact mul_ne_zero hb hb'
          · rw [map_mul, map_mul]; rw [← h, ← h']; ring
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro y y' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
          refine ⟨a * b' + a' * b, b * b', ?_, ?_⟩
          · rw [map_mul]; exact mul_ne_zero hb hb'
          · rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        neg_mem' := by
          rintro y ⟨a, b, hb, h⟩
          refine ⟨-a, b, hb, ?_⟩
          rw [map_neg, ← h]; ring
        inv_mem' := by
          rintro y ⟨a, b, hb, h⟩
          by_cases hy : y = 0
          · exact ⟨0, 1, by simp, by simp [hy]⟩
          · have hca : c a ≠ 0 := by rw [← h]; exact mul_ne_zero hy hb
            refine ⟨b, a, hca, ?_⟩
            rw [← h]; field_simp }
    let F' : IntermediateField ℚ Ω := F.toIntermediateField (fun r => by
      refine ⟨(r.num : B0), (r.den : B0), ?_, ?_⟩
      · rw [map_natCast]; exact Nat.cast_ne_zero.mpr r.den_nz
      · have h := congrArg (Rat.cast : ℚ → Ω) (Rat.mul_den_eq_num r)
        push_cast at h
        rw [map_natCast, map_intCast, eq_ratCast (algebraMap ℚ Ω) r]
        exact h)
    have hE1 : E₁ ≤ F' := by
      intro y hy
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E₁)) (⟨y, hy⟩ : ↥E₁)
      refine ⟨⟨φ1 a, Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)⟩,
        ⟨φ1 (b : 𝓞 E₁), Algebra.subset_adjoin (Or.inl ⟨b, rfl⟩)⟩, ?_, ?_⟩
      · have hb0 : (b : 𝓞 ↥E₁) ≠ 0 := nonZeroDivisors.coe_ne_zero b
        have : ((algebraMap (𝓞 ↥E₁) ↥E₁ (b : 𝓞 ↥E₁) : ↥E₁) : Ω) ≠ 0 := by
          intro h0
          have h1 : algebraMap (𝓞 ↥E₁) ↥E₁ (b : 𝓞 ↥E₁) = 0 := Subtype.ext h0
          exact hb0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 ↥E₁) ↥E₁)).mp h1)
        exact this
      · have := congrArg (fun z : ↥E₁ => (z : Ω)) hab
        exact this
    have hE2 : E₂ ≤ F' := by
      intro y hy
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E₂)) (⟨y, hy⟩ : ↥E₂)
      refine ⟨⟨φ2 a, Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)⟩,
        ⟨φ2 (b : 𝓞 E₂), Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)⟩, ?_, ?_⟩
      · have hb0 : (b : 𝓞 ↥E₂) ≠ 0 := nonZeroDivisors.coe_ne_zero b
        have : ((algebraMap (𝓞 ↥E₂) ↥E₂ (b : 𝓞 ↥E₂) : ↥E₂) : Ω) ≠ 0 := by
          intro h0
          have h1 : algebraMap (𝓞 ↥E₂) ↥E₂ (b : 𝓞 ↥E₂) = 0 := Subtype.ext h0
          exact hb0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 ↥E₂) ↥E₂)).mp h1)
        exact this
      · have := congrArg (fun z : ↥E₂ => (z : Ω)) hab
        exact this
    intro x
    have hx : (x : Ω) ∈ F' := (sup_le hE1 hE2) x.2
    obtain ⟨a, b, hb, h⟩ := hx
    refine ⟨a, b, fun h0 => hb (by rw [Subtype.ext h0 |>.trans rfl |> fun e => (show b = 0 from e)]; exact map_zero c), ?_⟩
    apply Subtype.ext
    exact h
  have hFU : Algebra.FormallyUnramified ℤ (B0 ⧸ (Ideal.span {(ℓ : ℤ)}).map (algebraMap ℤ B0)) := by
    set p : Ideal ℤ := Ideal.span {(ℓ : ℤ)} with hpdef
    set I0 : Ideal B0 := p.map (algebraMap ℤ B0) with hI0
    haveI hF1 : Algebra.FormallyUnramified ℤ (𝓞 E₁ ⧸ p.map (algebraMap ℤ (𝓞 E₁))) :=
      fu_quot ℓ hℓ h₁
    haveI hF2 : Algebra.FormallyUnramified ℤ (𝓞 E₂ ⧸ p.map (algebraMap ℤ (𝓞 E₂))) :=
      fu_quot ℓ hℓ h₂
    let χ1 : 𝓞 E₁ →+* B0 := φ1.codRestrict B0 (fun x => Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩))
    let χ2 : 𝓞 E₂ →+* B0 := φ2.codRestrict B0 (fun x => Algebra.subset_adjoin (Or.inr ⟨x, rfl⟩))
    have hle1 : p.map (algebraMap ℤ (𝓞 E₁)) ≤ I0.comap χ1 := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      show χ1 (algebraMap ℤ (𝓞 E₁) z) ∈ I0
      have : χ1 (algebraMap ℤ (𝓞 E₁) z) = algebraMap ℤ B0 z := by simp
      rw [this]; exact Ideal.mem_map_of_mem _ hz
    have hle2 : p.map (algebraMap ℤ (𝓞 E₂)) ≤ I0.comap χ2 := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      show χ2 (algebraMap ℤ (𝓞 E₂) z) ∈ I0
      have : χ2 (algebraMap ℤ (𝓞 E₂) z) = algebraMap ℤ B0 z := by simp
      rw [this]; exact Ideal.mem_map_of_mem _ hz
    let ψ1 := Ideal.quotientMap I0 χ1 hle1
    let ψ2 := Ideal.quotientMap I0 χ2 hle2
    let Λ : (𝓞 E₂ ⧸ p.map (algebraMap ℤ (𝓞 E₂))) ⊗[ℤ] (𝓞 E₁ ⧸ p.map (algebraMap ℤ (𝓞 E₁))) →ₐ[ℤ]
        (B0 ⧸ I0) :=
      Algebra.TensorProduct.lift ψ2.toIntAlgHom ψ1.toIntAlgHom (fun _ _ => Commute.all _ _)
    haveI : Algebra.FormallyUnramified ℤ
        ((𝓞 E₂ ⧸ p.map (algebraMap ℤ (𝓞 E₂))) ⊗[ℤ] (𝓞 E₁ ⧸ p.map (algebraMap ℤ (𝓞 E₁)))) :=
      @fu_tensor _ _ _ _ hF1 hF2
    have hΛ : ∀ a b, Λ (a ⊗ₜ b) = ψ2 a * ψ1 b := fun a b =>
      Algebra.TensorProduct.lift_tmul _ _ _ _ _
    have hsurj : Function.Surjective Λ := by
      intro y
      obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨o, rfl⟩ | ⟨o, rfl⟩
        · refine ⟨1 ⊗ₜ Ideal.Quotient.mk _ o, ?_⟩
          rw [hΛ, map_one, one_mul]
          rfl
        · refine ⟨Ideal.Quotient.mk _ o ⊗ₜ 1, ?_⟩
          rw [hΛ, map_one, mul_one]
          rfl
      | algebraMap r =>
        refine ⟨algebraMap ℤ _ r, ?_⟩
        rw [AlgHom.commutes]; rfl
      | add x y hx hy ihx ihy =>
        obtain ⟨t1, ht1⟩ := ihx
        obtain ⟨t2, ht2⟩ := ihy
        exact ⟨t1 + t2, by rw [map_add, ht1, ht2]; rfl⟩
      | mul x y hx hy ihx ihy =>
        obtain ⟨t1, ht1⟩ := ihx
        obtain ⟨t2, ht2⟩ := ihy
        exact ⟨t1 * t2, by rw [map_mul, ht1, ht2]; rfl⟩
    exact Algebra.FormallyUnramified.of_surjective Λ hsurj
  letI : Algebra B0 B := (Subalgebra.inclusion hB0B).toRingHom.toAlgebra
  haveI : IsScalarTower B0 B ↥(E₁ ⊔ E₂) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsFractionRing B0 ↥(E₁ ⊔ E₂) :=
    { map_units := fun y => by
        refine IsUnit.mk0 _ ?_
        have hy : (y : B0) ≠ 0 := nonZeroDivisors.coe_ne_zero y
        have : ((y : B0) : 𝓞 ↥(E₁ ⊔ E₂)) ≠ 0 := fun h => hy (Subtype.ext h)
        show (((y : B0) : 𝓞 ↥(E₁ ⊔ E₂)) : ↥(E₁ ⊔ E₂)) ≠ 0
        exact_mod_cast this
      surj := fun x => by
        obtain ⟨a, b, hb, h⟩ := hfrac x
        refine ⟨(a, ⟨b, mem_nonZeroDivisors_of_ne_zero (fun h0 => hb (by rw [h0]; rfl))⟩), h⟩
      exists_of_eq := fun {x y} h => ⟨1, by
        have : ((x : 𝓞 ↥(E₁ ⊔ E₂)) : ↥(E₁ ⊔ E₂)) = ((y : 𝓞 ↥(E₁ ⊔ E₂)) : ↥(E₁ ⊔ E₂)) := h
        have : (x : 𝓞 ↥(E₁ ⊔ E₂)) = y := by exact_mod_cast this
        simp [Subtype.ext this]⟩ }
  haveI : Module.Finite ℤ B := Module.Finite.of_injective B.val.toLinearMap Subtype.val_injective
  haveI : Module.Finite ℤ B0 := Module.Finite.of_injective B0.val.toLinearMap Subtype.val_injective
  have hq' : ((ℓ : ℤ) : B0) ∈ q.comap (algebraMap B0 B) := by
    show algebraMap B0 B ((ℓ : ℤ) : B0) ∈ q
    rw [map_intCast]; exact hq
  haveI hcore : Algebra.IsUnramifiedAt ℤ (q.comap (algebraMap B0 B)) :=
    core ℓ hℓ hFU _ hq'
  have hqne : q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hq
    have : ((ℓ : ℤ) : B) = 0 := hq
    have : (ℓ : B) = 0 := by exact_mod_cast this
    exact hℓ.ne_zero (by exact_mod_cast this)
  exact G (A0 := B0) (A1 := B) (L := ↥(E₁ ⊔ E₂))
    ((IsFractionRing.injective (𝓞 ↥(E₁ ⊔ E₂)) ↥(E₁ ⊔ E₂)).comp Subtype.val_injective) q hqne


theorem child2 (L : Type*) [Field L] [NumberField L]
    (B : Subalgebra ℤ (𝓞 L)) (hB : ∀ x : L, ∃ a b : B, (b : 𝓞 L) ≠ 0 ∧ x * ((b : 𝓞 L) : L) = ((a : 𝓞 L) : L))
    (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥)
    [Algebra.IsUnramifiedAt ℤ (P.comap B.val.toRingHom)] :
    Algebra.IsUnramifiedAt ℤ P := by
  haveI : IsFractionRing B L :=
    { map_units := fun y => by
        refine IsUnit.mk0 _ ?_
        have hy : (y : B) ≠ 0 := nonZeroDivisors.coe_ne_zero y
        have : ((y : B) : 𝓞 L) ≠ 0 := fun h => hy (Subtype.ext h)
        show (((y : B) : 𝓞 L) : L) ≠ 0
        exact_mod_cast this
      surj := fun x => by
        obtain ⟨a, b, hb, h⟩ := hB x
        refine ⟨(a, ⟨b, mem_nonZeroDivisors_of_ne_zero (fun h0 => hb (by rw [h0]; rfl))⟩), h⟩
      exists_of_eq := fun {x y} h => ⟨1, by
        have : ((x : 𝓞 L) : L) = ((y : 𝓞 L) : L) := h
        have : (x : 𝓞 L) = y := by exact_mod_cast this
        simp [Subtype.ext this]⟩ }
  haveI : Module.Finite ℤ B := Module.Finite.of_injective B.val.toLinearMap Subtype.val_injective
  haveI : Algebra.IsUnramifiedAt ℤ (P.comap (algebraMap B (𝓞 L))) :=
    ‹Algebra.IsUnramifiedAt ℤ (P.comap B.val.toRingHom)›
  exact G (A0 := B) (A1 := 𝓞 L) (L := L) (IsFractionRing.injective (𝓞 L) L) P hP


theorem sup {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (E₁ E₂ : IntermediateField ℚ Ω) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (h₁ : Algebra.IsUnramifiedIn (𝓞 E₁) (Ideal.span {(ℓ : ℤ)}))
    (h₂ : Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(ℓ : ℤ)})) :
    Algebra.IsUnramifiedIn (𝓞 ↥(E₁ ⊔ E₂)) (Ideal.span {(ℓ : ℤ)}) := by
  intro P hP hlo
  haveI : NumberField E₁ := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ E₁› using 2; apply Subsingleton.elim)
  haveI : NumberField E₂ := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ E₂› using 2; apply Subsingleton.elim)
  haveI : FiniteDimensional ℚ ↥(E₁ ⊔ E₂) := inferInstance
  haveI : NumberField ↥(E₁ ⊔ E₂) := @NumberField.mk _ _ inferInstance (by convert ‹FiniteDimensional ℚ ↥(E₁ ⊔ E₂)› using 2; apply Subsingleton.elim)
  have hlP : ((ℓ : ℤ) : 𝓞 ↥(E₁ ⊔ E₂)) ∈ P := by
    have h0 : (ℓ : ℤ) ∈ P.under ℤ := hlo.over ▸ Ideal.mem_span_singleton_self _
    simpa using h0
  have hPne : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hlP
    have : (ℓ : 𝓞 ↥(E₁ ⊔ E₂)) = 0 := by exact_mod_cast hlP
    exact hℓ.ne_zero (by exact_mod_cast this)
  haveI hq : Algebra.IsUnramifiedAt ℤ (P.comap (⊤ : Subalgebra ℤ (𝓞 ↥(E₁ ⊔ E₂))).val.toRingHom) :=
    NFUS.child1 E₁ E₂ ℓ hℓ h₁ h₂ ⊤ (fun x _ => trivial) _ (by
      show (⊤ : Subalgebra ℤ (𝓞 ↥(E₁ ⊔ E₂))).val.toRingHom ((ℓ : ℤ) : ↥(⊤ : Subalgebra ℤ (𝓞 ↥(E₁ ⊔ E₂)))) ∈ P
      simpa using hlP)
  exact NFUS.child2 ↥(E₁ ⊔ E₂) ⊤ (fun x => by
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 ↥(E₁ ⊔ E₂))) x
    exact ⟨⟨a, trivial⟩, ⟨b, trivial⟩, nonZeroDivisors.coe_ne_zero b, h⟩) P hPne

end NFUS

namespace CYR

theorem unr_transfer {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (e : A ≃ₐ[ℤ] B) (p : Ideal ℤ)
    (h : Algebra.IsUnramifiedIn A p) : Algebra.IsUnramifiedIn B p := by
  intro P hP hlo
  have hQ : (P.comap e).IsPrime := Ideal.comap_isPrime _ _
  have hQl : (P.comap e).LiesOver p := by
    refine ⟨?_⟩
    rw [hlo.over]
    ext x
    simp [Ideal.mem_comap]
  have := h (P.comap e) hQ hQl
  exact Algebra.FormallyUnramified.of_equiv
    (Localization.localAlgEquiv (P.comap e) P e rfl)

theorem unr_algEquiv {A B : Type*} [Field A] [Field B] [NumberField A] [NumberField B]
    (e : A ≃ₐ[ℚ] B) (ℓ : ℕ)
    (h : Algebra.IsUnramifiedIn (𝓞 A) (Ideal.span {(ℓ : ℤ)})) :
    Algebra.IsUnramifiedIn (𝓞 B) (Ideal.span {(ℓ : ℤ)}) := by
  let R : 𝓞 A ≃+* 𝓞 B := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let eZ : 𝓞 A ≃ₐ[ℤ] 𝓞 B := AlgEquiv.ofRingEquiv (f := R) (fun x => by simp)
  exact unr_transfer eZ _ h

theorem nfus_sup {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (E₁ E₂ : IntermediateField ℚ Ω) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (h₁ : Algebra.IsUnramifiedIn (𝓞 E₁) (Ideal.span {(ℓ : ℤ)}))
    (h₂ : Algebra.IsUnramifiedIn (𝓞 E₂) (Ideal.span {(ℓ : ℤ)})) :
    Algebra.IsUnramifiedIn (𝓞 ↥(E₁ ⊔ E₂)) (Ideal.span {(ℓ : ℤ)}) :=
  NFUS.sup E₁ E₂ ℓ hℓ h₁ h₂


theorem cyc_uniq {G : Type*} [Group G] [Finite G] [IsCyclic G] (H₁ H₂ : Subgroup G)
    (h : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  set n := Nat.card H₁ with hn
  have hn0 : 0 < n := Nat.card_pos
  let S : Finset G := Finset.univ.filter (fun x => x ^ n = 1)
  have hS : S.card ≤ n := IsCyclic.card_pow_eq_one_le hn0
  have key : ∀ H : Subgroup G, Nat.card H = n → ∀ x ∈ H, x ∈ S := by
    intro H hH x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
    rw [hH] at this
    simpa using congrArg Subtype.val this
  have hsub : ∀ H : Subgroup G, Nat.card H = n → (H : Set G).toFinset ⊆ S := by
    intro H hH x hx
    exact key H hH x (by simpa using hx)
  have hcard : ∀ H : Subgroup G, (H : Set G).toFinset.card = Nat.card H := by
    intro H
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
    rfl
  have e1 := Finset.eq_of_subset_of_card_le (hsub H₁ rfl) (by rw [hcard]; exact hS)
  have e2 := Finset.eq_of_subset_of_card_le (hsub H₂ h.symm) (by rw [hcard, ← h]; exact hS)
  ext x
  have a1 : x ∈ H₁ ↔ x ∈ S := by rw [← e1]; simp
  have a2 : x ∈ H₂ ↔ x ∈ S := by rw [← e2]; simp
  rw [a1, a2]

theorem cyc_exists {G : Type*} [Group G] [Finite G] [IsCyclic G] (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hd0 : d ≠ 0 := fun h => by rw [h] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) hpos.ne'
  obtain ⟨e, he⟩ := hd
  have he0 : e ≠ 0 := fun h => by rw [h] at he; simp at he; omega
  refine ⟨Subgroup.zpowers (g ^ e), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd he0 (by rw [hg, he]; exact Dvd.intro_left _ rfl), hg, he]
  exact Nat.mul_div_cancel d (Nat.pos_of_ne_zero he0)


theorem H1
    (E₁ E₂ : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
    [IsAbelianGalois ℚ E₁] [IsAbelianGalois ℚ E₂] (p a b : ℕ) (hp : p.Prime)
    (h₁ : Module.finrank ℚ E₁ = p ^ a) (h₂ : Module.finrank ℚ E₂ = p ^ b) :
    IsAbelianGalois ℚ ↥(E₁ ⊔ E₂) ∧ ∃ j : ℕ, Module.finrank ℚ ↥(E₁ ⊔ E₂) = p ^ j := by
  have h1 : @Normal ℚ E₁ _ _ E₁.algebra' := by convert (inferInstance : IsGalois ℚ E₁).to_normal; exact Subsingleton.elim _ _
  have h2 : @Normal ℚ E₂ _ _ E₂.algebra' := by convert (inferInstance : IsGalois ℚ E₂).to_normal; exact Subsingleton.elim _ _
  haveI hN : Normal ℚ ↥(E₁ ⊔ E₂) := by
    convert IntermediateField.normal_sup ℚ _ E₁ E₂; exact Subsingleton.elim _ _
  haveI hG : IsGalois ℚ ↥(E₁ ⊔ E₂) := { to_normal := hN }
  haveI : FiniteDimensional ℚ ↥(E₁ ⊔ E₂) := inferInstance
  let M := E₁ ⊔ E₂
  have hle1 : E₁ ≤ M := le_sup_left
  have hle2 : E₂ ≤ M := le_sup_right
  -- restriction homomorphisms
  letI : Algebra E₁ M := (IntermediateField.inclusion hle1).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ E₁ M := IsScalarTower.of_algebraMap_eq' (IntermediateField.inclusion hle1).comp_algebraMap.symm
  letI : Algebra E₂ M := (IntermediateField.inclusion hle2).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ E₂ M := IsScalarTower.of_algebraMap_eq' (IntermediateField.inclusion hle2).comp_algebraMap.symm
  let Φ₁ : (M ≃ₐ[ℚ] M) →* (E₁ ≃ₐ[ℚ] E₁) := AlgEquiv.restrictNormalHom E₁
  let Φ₂ : (M ≃ₐ[ℚ] M) →* (E₂ ≃ₐ[ℚ] E₂) := AlgEquiv.restrictNormalHom E₂
  let Φ : (M ≃ₐ[ℚ] M) →* (E₁ ≃ₐ[ℚ] E₁) × (E₂ ≃ₐ[ℚ] E₂) := MonoidHom.prod Φ₁ Φ₂
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have e1 : Φ₁ σ = 1 := congrArg Prod.fst hσ
    have e2 : Φ₂ σ = 1 := congrArg Prod.snd hσ
    have c1 : ∀ x : E₁, σ (IntermediateField.inclusion hle1 x) = IntermediateField.inclusion hle1 x := by
      intro x
      have := AlgEquiv.restrictNormal_commutes σ E₁ x
      have h' : σ.restrictNormal E₁ = 1 := e1
      rw [h'] at this
      exact this.symm
    have c2 : ∀ x : E₂, σ (IntermediateField.inclusion hle2 x) = IntermediateField.inclusion hle2 x := by
      intro x
      have := AlgEquiv.restrictNormal_commutes σ E₂ x
      have h' : σ.restrictNormal E₂ = 1 := e2
      rw [h'] at this
      exact this.symm
    let Eq : Subalgebra ℚ M := AlgHom.equalizer (σ : M →ₐ[ℚ] M) (AlgHom.id ℚ M)
    let T : Subalgebra ℚ (AlgebraicClosure ℚ) := Eq.map M.val
    have hT1 : E₁.toSubalgebra ≤ T := by
      intro x hx
      exact ⟨IntermediateField.inclusion hle1 ⟨x, hx⟩, c1 ⟨x, hx⟩, rfl⟩
    have hT2 : E₂.toSubalgebra ≤ T := by
      intro x hx
      exact ⟨IntermediateField.inclusion hle2 ⟨x, hx⟩, c2 ⟨x, hx⟩, rfl⟩
    have hMT : M.toSubalgebra ≤ T := by
      rw [IntermediateField.sup_toSubalgebra_of_left]
      exact sup_le hT1 hT2
    ext m
    obtain ⟨y, hy, hym⟩ := hMT m.2
    have : y = m := Subtype.ext hym
    subst this
    exact congrArg Subtype.val (show σ y = y from hy)
  have hcomm : ∀ σ τ : (M ≃ₐ[ℚ] M), σ * τ = τ * σ := by
    intro σ τ
    apply hinj
    rw [map_mul, map_mul]
    exact Prod.ext (IsMulCommutative.is_comm.comm _ _) (IsMulCommutative.is_comm.comm _ _)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) ∣ Nat.card ((E₁ ≃ₐ[ℚ] E₁) × (E₂ ≃ₐ[ℚ] E₂)) := Subgroup.card_dvd_of_injective Φ hinj
  rw [Nat.card_prod] at hcard
  simp only [IsGalois.card_aut_eq_finrank, h₁, h₂] at hcard
  refine ⟨{ is_comm := ⟨hcomm⟩ }, ?_⟩
  rw [← pow_add] at hcard
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hcard
  exact ⟨j, hj⟩

theorem H2
    (E₁ E₂ : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E₁] [FiniteDimensional ℚ E₂]
    [IsGalois ℚ E₁] [IsGalois ℚ E₂]
    (hc : IsCyclic (↥(E₁ ⊔ E₂) ≃ₐ[ℚ] ↥(E₁ ⊔ E₂)))
    (h : Module.finrank ℚ E₁ = Module.finrank ℚ E₂) : E₁ = E₂ := by
  have h1 : @Normal ℚ E₁ _ _ E₁.algebra' := by convert ‹IsGalois ℚ E₁›.to_normal; exact Subsingleton.elim _ _
  have h2 : @Normal ℚ E₂ _ _ E₂.algebra' := by convert ‹IsGalois ℚ E₂›.to_normal; exact Subsingleton.elim _ _
  haveI hN : Normal ℚ ↥(E₁ ⊔ E₂) := by
    convert IntermediateField.normal_sup ℚ _ E₁ E₂; exact Subsingleton.elim _ _
  haveI : IsGalois ℚ ↥(E₁ ⊔ E₂) := { to_normal := hN }
  haveI : FiniteDimensional ℚ ↥(E₁ ⊔ E₂) := inferInstance
  haveI : Finite (↥(E₁ ⊔ E₂) ≃ₐ[ℚ] ↥(E₁ ⊔ E₂)) := inferInstance
  let A₁ : IntermediateField ℚ ↥(E₁ ⊔ E₂) := (IntermediateField.inclusion (le_sup_left : E₁ ≤ E₁ ⊔ E₂)).fieldRange
  let A₂ : IntermediateField ℚ ↥(E₁ ⊔ E₂) := (IntermediateField.inclusion (le_sup_right : E₂ ≤ E₁ ⊔ E₂)).fieldRange
  have hA₁ : Module.finrank ℚ A₁ = Module.finrank ℚ E₁ :=
    (LinearEquiv.finrank_eq (AlgEquiv.ofInjectiveField (IntermediateField.inclusion (le_sup_left : E₁ ≤ E₁ ⊔ E₂))).toLinearEquiv).symm
  have hA₂ : Module.finrank ℚ A₂ = Module.finrank ℚ E₂ :=
    (LinearEquiv.finrank_eq (AlgEquiv.ofInjectiveField (IntermediateField.inclusion (le_sup_right : E₂ ≤ E₁ ⊔ E₂))).toLinearEquiv).symm
  have hpos : 0 < Module.finrank ℚ E₁ := Module.finrank_pos
  have t1 := Module.finrank_mul_finrank ℚ A₁ ↥(E₁ ⊔ E₂)
  have t2 := Module.finrank_mul_finrank ℚ A₂ ↥(E₁ ⊔ E₂)
  have hr : Module.finrank A₁ ↥(E₁ ⊔ E₂) = Module.finrank A₂ ↥(E₁ ⊔ E₂) := by
    rw [hA₁] at t1
    rw [hA₂, ← h] at t2
    exact Nat.eq_of_mul_eq_mul_left hpos (t1.trans t2.symm)
  have hH : A₁.fixingSubgroup = A₂.fixingSubgroup := by
    apply cyc_uniq
    rw [IsGalois.card_fixingSubgroup_eq_finrank, IsGalois.card_fixingSubgroup_eq_finrank, hr]
  have hA : A₁ = A₂ := by
    rw [← IsGalois.fixedField_fixingSubgroup A₁, ← IsGalois.fixedField_fixingSubgroup A₂, hH]
  ext x
  constructor
  · intro hx
    have : (⟨x, (le_sup_left : E₁ ≤ E₁ ⊔ E₂) hx⟩ : ↥(E₁ ⊔ E₂)) ∈ A₁ := ⟨⟨x, hx⟩, rfl⟩
    rw [hA] at this
    obtain ⟨y, hy⟩ := this
    have := congrArg Subtype.val hy
    simp at this
    rw [← this]; exact y.2
  · intro hx
    have : (⟨x, (le_sup_right : E₂ ≤ E₁ ⊔ E₂) hx⟩ : ↥(E₁ ⊔ E₂)) ∈ A₂ := ⟨⟨x, hx⟩, rfl⟩
    rw [← hA] at this
    obtain ⟨y, hy⟩ := this
    have := congrArg Subtype.val hy
    simp at this
    rw [← this]; exact y.2


theorem unr_sub {F L : Type*} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    (ℓ : ℕ) (h : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(ℓ : ℤ)})) :
    Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(ℓ : ℤ)}) := by
  intro P hP hlo
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) P ⊥
    (by
      rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))]
      exact bot_le)
  haveI : Q.LiesOver P := ⟨hQP.symm⟩
  haveI : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := Ideal.LiesOver.trans Q P _
  have := h Q hQ inferInstance
  exact Algebra.IsUnramifiedAt.of_liesOver ℤ P Q

theorem H4 (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ F : IntermediateField ℚ (CyclotomicField (p ^ (k + 1)) ℚ),
      Module.finrank ℚ F = p ^ k ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(ℓ : ℤ)}) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let L := CyclotomicField (p ^ (k + 1)) ℚ
  haveI : IsCyclotomicExtension {p ^ (k + 1)} ℚ L := CyclotomicField.isCyclotomicExtension (p ^ (k + 1)) ℚ
  haveI : NumberField L := IsCyclotomicExtension.numberField {p ^ (k + 1)} ℚ L
  haveI : IsGalois ℚ L := IsCyclotomicExtension.isGalois {p ^ (k + 1)} ℚ L
  let e : Gal(L/ℚ) ≃* (ZMod (p ^ (k + 1)))ˣ := IsCyclotomicExtension.Rat.galEquivZMod (p ^ (k + 1)) L
  haveI hcyc : IsCyclic Gal(L/ℚ) := (MulEquiv.isCyclic e).mpr (ZMod.isCyclic_units_of_prime_pow p hp hp2 (k + 1))
  have hfr : Module.finrank ℚ L = p ^ k * (p - 1) := by
    rw [IsCyclotomicExtension.Rat.finrank (p ^ (k + 1)) L, Nat.totient_prime_pow_succ hp]
  have hcard : Nat.card Gal(L/ℚ) = p ^ k * (p - 1) := by rw [IsGalois.card_aut_eq_finrank, hfr]
  obtain ⟨H, hH⟩ := cyc_exists (G := Gal(L/ℚ)) (p - 1) (by rw [hcard]; exact Dvd.intro_left _ rfl)
  refine ⟨IntermediateField.fixedField H, ?_, ?_⟩
  · have h1 := IntermediateField.finrank_fixedField_eq_card H
    have h2 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) L
    rw [h1, hH, hfr] at h2
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    exact Nat.eq_of_mul_eq_mul_right hp1 h2
  · intro ℓ hℓ hne
    have hcop : ¬ ℓ ∣ p ^ (k + 1) := fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow hd))
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    have hL : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(ℓ : ℤ)}) := by
      rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
      intro P _ hP
      rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(ℓ : ℤ)}) P Gal(L/ℚ)]
      exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd ℓ L hcop
    haveI : NumberField (IntermediateField.fixedField H) := NumberField.of_module_finite ℚ _
    exact unr_sub (F := IntermediateField.fixedField H) (L := L) ℓ hL

theorem main (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K] (p k : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hK : Module.finrank ℚ K = p ^ k)
    (hunr : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(ℓ : ℤ)})) :
    ∃ N : ℕ, Nonempty (K →ₐ[ℚ] CyclotomicField (p ^ N) ℚ) := by
  refine ⟨k + 1, ?_⟩
  obtain ⟨F, hF, hFunr⟩ := H4 p k hp hp2
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NumberField (CyclotomicField (p ^ (k + 1)) ℚ) := inferInstance
  haveI : IsCyclotomicExtension {p ^ (k + 1)} ℚ (CyclotomicField (p ^ (k + 1)) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p ^ (k + 1)) ℚ
  haveI : IsAbelianGalois ℚ (CyclotomicField (p ^ (k + 1)) ℚ) := IsCyclotomicExtension.isAbelianGalois {p ^ (k + 1)} ℚ _
  let Ω := AlgebraicClosure ℚ
  let φ : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  let ψ : CyclotomicField (p ^ (k + 1)) ℚ →ₐ[ℚ] Ω := IsAlgClosed.lift
  let E₁ : IntermediateField ℚ Ω := φ.fieldRange
  let E₂ : IntermediateField ℚ Ω := F.map ψ
  let eK : K ≃ₐ[ℚ] E₁ := AlgEquiv.ofInjectiveField φ
  let eF : F ≃ₐ[ℚ] E₂ := IntermediateField.equivMap F ψ
  haveI : NumberField F := NumberField.of_module_finite ℚ F
  haveI : Module.Finite ℚ E₁ := Module.Finite.equiv eK.toLinearEquiv
  haveI : NumberField E₁ := NumberField.of_module_finite ℚ E₁
  haveI : Module.Finite ℚ E₂ := Module.Finite.equiv eF.toLinearEquiv
  haveI : NumberField E₂ := NumberField.of_module_finite ℚ E₂
  haveI : IsAbelianGalois ℚ F := IsAbelianGalois.tower_bot ℚ F (CyclotomicField (p ^ (k + 1)) ℚ)
  haveI : IsAbelianGalois ℚ E₁ := IsAbelianGalois.of_algHom eK.symm.toAlgHom
  haveI : IsAbelianGalois ℚ E₂ := IsAbelianGalois.of_algHom eF.symm.toAlgHom
  have hE₁ : Module.finrank ℚ E₁ = p ^ k := by rw [← hK]; exact (LinearEquiv.finrank_eq eK.toLinearEquiv).symm
  have hE₂ : Module.finrank ℚ E₂ = p ^ k := by rw [← hF]; exact (LinearEquiv.finrank_eq eF.toLinearEquiv).symm
  obtain ⟨hab, j, hj⟩ := H1 E₁ E₂ p k k hp hE₁ hE₂
  haveI : NumberField ↥(E₁ ⊔ E₂) := NumberField.of_module_finite ℚ ↥(E₁ ⊔ E₂)
  have hu : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      Algebra.IsUnramifiedIn (𝓞 ↥(E₁ ⊔ E₂)) (Ideal.span {(ℓ : ℤ)}) := fun ℓ hℓ hne =>
    nfus_sup E₁ E₂ ℓ hℓ (unr_algEquiv eK ℓ (hunr ℓ hℓ hne)) (unr_algEquiv eF ℓ (hFunr ℓ hℓ hne))
  have hcyc := NumberField.isCyclic_algEquiv_of_isUnramifiedIn_of_ne_two ↥(E₁ ⊔ E₂) p j hp hp2 hj hu
  have heq : E₁ = E₂ := H2 E₁ E₂ hcyc (by rw [hE₁, hE₂])
  have hle : E₁ ≤ E₂ := heq.le
  exact ⟨F.val.comp ((eF.symm.toAlgHom).comp ((IntermediateField.inclusion hle).comp eK.toAlgHom))⟩


end CYR

theorem solution
    (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K] (p k : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hK : Module.finrank ℚ K = p ^ k)
    (hunr : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(ℓ : ℤ)})) :
    ∃ N : ℕ, Nonempty (K →ₐ[ℚ] CyclotomicField (p ^ N) ℚ) :=
  CYR.main K p k hp hp2 hK hunr
