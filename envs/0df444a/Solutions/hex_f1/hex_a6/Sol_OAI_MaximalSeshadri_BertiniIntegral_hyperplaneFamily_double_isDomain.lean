-- Prove2me | solution 1 for OAI.MaximalSeshadri.BertiniIntegral.hyperplaneFamily_double_isDomain
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:22:20.051886+00:00
-- url     : https://prove2.me/submissions/23feed1f-9244-42bc-812a-d201f1fe98b8

import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

open scoped TensorProduct
open OAI OAI.MaximalSeshadri.BertiniIntegral

namespace P2M_f1a675ac

open MvPolynomial

open scoped nonZeroDivisors

theorem N1 {D : Type*} [CommRing D] [IsDomain D] (a g : D) (ha : a ≠ 0)
    (hcop : ∀ r, a ∣ g * r → a ∣ r) :
    Prime (Polynomial.C a * Polynomial.X + Polynomial.C g) := by
  have C2 : ∀ h : Polynomial D, (Polynomial.C a * Polynomial.X + Polynomial.C g) ∣
      Polynomial.C a * h → (Polynomial.C a * Polynomial.X + Polynomial.C g) ∣ h := by
    rintro h ⟨q, hq⟩
    have hdiv : Polynomial.C a ∣ q := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro k
      apply hcop
      have h1 : Polynomial.C g * q = Polynomial.C a * (h - Polynomial.X * q) := by
        linear_combination -hq
      have h2 := congrArg (fun p => Polynomial.coeff p k) h1
      simp only [Polynomial.coeff_C_mul] at h2
      exact ⟨_, h2⟩
    obtain ⟨q', rfl⟩ := hdiv
    refine ⟨q', ?_⟩
    have hCa : (Polynomial.C a : Polynomial D) ≠ 0 := by simpa using ha
    apply mul_left_cancel₀ hCa
    rw [hq]; ring
  let L := FractionRing D
  let ι : D →+* L := algebraMap D L
  have hι : Function.Injective ι := IsFractionRing.injective D L
  have hιa : ι a ≠ 0 := by
    intro h; apply ha; apply hι; rw [h, map_zero]
  let z : L := - ι g / ι a
  let ev : Polynomial D →+* L := Polynomial.eval₂RingHom ι z
  have hevF : ev (Polynomial.C a * Polynomial.X + Polynomial.C g) = 0 := by
    show Polynomial.eval₂ ι z (Polynomial.C a * Polynomial.X + Polynomial.C g) = 0
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    have : ι a * z = - ι g := by
      simp only [z]
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hιa, mul_one]
    rw [this, neg_add_cancel]
  have C1 : ∀ n : ℕ, ∀ p : Polynomial D, p.natDegree ≤ n → ev p = 0 →
      (Polynomial.C a * Polynomial.X + Polynomial.C g) ∣ p := by
    intro n
    induction n with
    | zero =>
      intro p hp hev
      rw [Polynomial.eq_C_of_natDegree_le_zero hp] at hev ⊢
      have : p.coeff 0 = 0 := by
        apply hι
        rw [map_zero]
        simpa [ev] using hev
      rw [this, map_zero]
      exact dvd_zero _
    | succ n ih =>
      intro p hp hev
      have hexp : (Polynomial.C a * Polynomial.X + Polynomial.C g) *
          (Polynomial.C (p.coeff (n+1)) * Polynomial.X ^ n) =
          Polynomial.C (a * p.coeff (n+1)) * Polynomial.X ^ (n+1) +
            Polynomial.C (g * p.coeff (n+1)) * Polynomial.X ^ n := by
        simp only [map_mul]; ring
      have hdeg : (Polynomial.C a * p - (Polynomial.C a * Polynomial.X + Polynomial.C g) *
          (Polynomial.C (p.coeff (n+1)) * Polynomial.X ^ n)).natDegree ≤ n := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        rcases Nat.lt_or_ge (n+1) N with h | h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h)]
          rw [if_neg (by omega), if_neg (by omega)]; ring
        · have : N = n + 1 := by omega
          subst this
          rw [if_pos rfl, if_neg (by omega)]; ring
      have hev' : ev (Polynomial.C a * p - (Polynomial.C a * Polynomial.X + Polynomial.C g) *
          (Polynomial.C (p.coeff (n+1)) * Polynomial.X ^ n)) = 0 := by
        rw [map_sub, map_mul, map_mul, hev, hevF]; ring
      have h1 := ih _ hdeg hev'
      have h2 : (Polynomial.C a * Polynomial.X + Polynomial.C g) ∣ Polynomial.C a * p := by
        have := dvd_add h1 (dvd_mul_right (Polynomial.C a * Polynomial.X + Polynomial.C g)
          (Polynomial.C (p.coeff (n+1)) * Polynomial.X ^ n))
        simpa using this
      exact C2 p h2
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg ev h0
    rw [hevF, map_zero] at this
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
    simp at h1
    exact ha h1
  · intro hu
    have := hu.map ev
    rw [hevF] at this
    exact not_isUnit_zero this
  · intro p q hpq
    have h1 : ev (p * q) = 0 := by
      obtain ⟨r, hr⟩ := hpq; rw [hr, map_mul, hevF, zero_mul]
    rw [map_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · left; exact C1 _ p le_rfl h
    · right; exact C1 _ q le_rfl h

theorem theta {R S : Type*} [CommRing R] [Fintype S] [DecidableEq S] (j : S) (e : S → R) :
    ∃ Θ : MvPolynomial S R ≃+* Polynomial (MvPolynomial {s // s ≠ j} R),
      Θ (∑ s, C (e s) * X s) = Polynomial.C (C (e j)) * Polynomial.X +
        Polynomial.C (∑ s : {s // s ≠ j}, C (e s) * X s) := by
  let E : Option {s // s ≠ j} ≃ S := Equiv.optionSubtypeNe j
  let Θ1 : MvPolynomial S R ≃ₐ[R] MvPolynomial (Option {s // s ≠ j}) R :=
    MvPolynomial.renameEquiv R E.symm
  let Θ2 := MvPolynomial.optionEquivLeft R {s // s ≠ j}
  refine ⟨(Θ1.trans Θ2).toRingEquiv, ?_⟩
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
  have hj : E.symm j = none := Equiv.optionSubtypeNe_symm_self j
  have hs : ∀ s : {s // s ≠ j}, E.symm s.1 = some s := fun s =>
    Equiv.optionSubtypeNe_symm_of_ne s.2
  simp [Θ1, Θ2, hj, hs, MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_C, map_sum]

theorem C_mem_nzd {R S : Type*} [CommRing R] (r : R) (hr : r ∈ R⁰) :
    (C r : MvPolynomial S R) ∈ (MvPolynomial S R)⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  ext d
  have := congrArg (fun p => MvPolynomial.coeff d p) hx
  simp only [mul_comm x, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at this
  rw [mul_comm] at this
  rw [MvPolynomial.coeff_zero]
  exact (mem_nonZeroDivisors_iff_right.mp hr) _ this

theorem N2' {R S : Type*} [CommRing R] [Fintype S] [DecidableEq S] (j : S) (e : S → R)
    (hj : e j ∈ R⁰) :
    (∑ s, C (e s) * X s : MvPolynomial S R) ∈ (MvPolynomial S R)⁰ := by
  obtain ⟨Θ, hΘ⟩ := theta j e
  have h1 : Θ (∑ s, C (e s) * X s) ∈ (Polynomial (MvPolynomial {s // s ≠ j} R))⁰ := by
    rw [hΘ]
    apply Polynomial.mem_nonzeroDivisors_of_coeff_mem 1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simpa using C_mem_nzd (S := {s // s ≠ j}) (e j) hj
  rw [mem_nonZeroDivisors_iff_right] at h1 ⊢
  intro y hy
  have := h1 (Θ y) (by rw [← map_mul, hy, map_zero])
  exact Θ.injective (by rw [this, map_zero])

theorem prime_part {B σ : Type*} [CommRing B] [IsDomain B] [Fintype σ] [DecidableEq σ]
    (δ : σ → B) (i j : σ) (hji : j ≠ i) (hi : δ i ≠ 0)
    (hij : ∀ r, δ i ∣ δ j * r → δ i ∣ r) :
    (Ideal.span {∑ t, C (δ t) * X t} : Ideal (MvPolynomial σ B)).IsPrime := by
  obtain ⟨Θ, hΘ⟩ := theta i δ
  set g : MvPolynomial {s // s ≠ i} B := ∑ s : {s // s ≠ i}, C (δ s) * X s with hg
  have hcop : ∀ r : MvPolynomial {s // s ≠ i} B, C (δ i) ∣ g * r → C (δ i) ∣ r := by
    let q := Ideal.Quotient.mk (Ideal.span {δ i})
    have hq : ∀ r', q r' = 0 ↔ δ i ∣ r' := by
      intro r'; rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    intro r hr
    rw [MvPolynomial.C_dvd_iff_map_hom_eq_zero q (δ i) hq] at hr ⊢
    rw [map_mul] at hr
    have hG : MvPolynomial.map q g ∈
        (MvPolynomial {s // s ≠ i} (B ⧸ Ideal.span {δ i}))⁰ := by
      have : MvPolynomial.map q g = ∑ s : {s // s ≠ i}, C (q (δ s)) * X s := by
        simp [hg]
      rw [this]
      apply N2' (⟨j, hji⟩ : {s // s ≠ i}) (fun s => q (δ s))
      rw [mem_nonZeroDivisors_iff_right]
      intro y hy
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, hq, mul_comm] at hy
      rw [hq]
      exact hij r' hy
    exact (mem_nonZeroDivisors_iff_left.mp hG) _ hr
  have hCi : (C (δ i) : MvPolynomial {s // s ≠ i} B) ≠ 0 := by
    intro h; apply hi; simpa using h
  have hF := N1 (C (δ i)) g hCi hcop
  rw [← hΘ, MulEquiv.prime_iff] at hF
  rw [Ideal.span_singleton_prime hF.ne_zero]
  exact hF

end P2M_f1a675ac

attribute [local instance] MvPolynomial.algebraMvPolynomial
attribute [local instance] Classical.propDecidable

theorem solution {K A σ : Type*} [Field K]
    [CommRing A] [Algebra K A] [Fintype σ] [IsDomain (A ⊗[K] A)]
    [Algebra (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)]
    [IsScalarTower (MvPolynomial σ K) (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)]
    (v : σ → A)
    (heq : algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A) Polynomial.X =
      homogeneousLinearForm v)
    (i j : σ) (hji : j ≠ i)
    (hi : v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i ≠ 0)
    (hij : ∀ r : A ⊗[K] A,
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣
        (v j ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v j) * r →
      (v i ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v i) ∣ r) :
    IsDomain (MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A) := by
  -- the polynomial side
  let δ : σ → A ⊗[K] A := fun t => v t ⊗ₜ[K] (1 : A) - (1 : A) ⊗ₜ[K] v t
  let f : MvPolynomial σ (A ⊗[K] A) := ∑ t, MvPolynomial.C (δ t) * MvPolynomial.X t
  have hprime : (Ideal.span {f}).IsPrime :=
    P2M_f1a675ac.prime_part δ i j hji hi hij
  have : IsDomain (MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f}) := Ideal.Quotient.isDomain _
  -- basic facts about the given algebra structure
  have hsc : ∀ c : MvPolynomial σ K,
      algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A) (Polynomial.C c) =
        MvPolynomial.map (algebraMap K A) c := by
    intro c
    have h1 : algebraMap (MvPolynomial σ K) (Polynomial (MvPolynomial σ K)) c = Polynomial.C c :=
      rfl
    rw [← h1, ← IsScalarTower.algebraMap_apply, MvPolynomial.algebraMap_def]
  have hX : algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A) Polynomial.X =
      ∑ t, MvPolynomial.C (v t) * MvPolynomial.X t := by
    rw [heq]; rfl
  have hXt : ∀ t, algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)
      (Polynomial.C (MvPolynomial.X t)) = MvPolynomial.X t := by
    intro t; rw [hsc, MvPolynomial.map_X]
  have hCk : ∀ k : K, algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)
      (Polynomial.C (MvPolynomial.C k)) = MvPolynomial.C (algebraMap K A k) := by
    intro k; rw [hsc, MvPolynomial.map_C]
  have hmove : ∀ (s : Polynomial (MvPolynomial σ K)) (x y : MvPolynomial σ A),
      (algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A) s * x) ⊗ₜ[Polynomial (MvPolynomial σ K)] y =
        x ⊗ₜ[Polynomial (MvPolynomial σ K)]
          (algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A) s * y) := by
    intro s x y
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact TensorProduct.smul_tmul (R := Polynomial (MvPolynomial σ K))
      (R' := Polynomial (MvPolynomial σ K)) (M := MvPolynomial σ A) (N := MvPolynomial σ A) s x y
  have hXt' : ∀ t (y : MvPolynomial σ A),
      (MvPolynomial.X t : MvPolynomial σ A) ⊗ₜ[Polynomial (MvPolynomial σ K)] y =
        (1 : MvPolynomial σ A) ⊗ₜ[Polynomial (MvPolynomial σ K)] (MvPolynomial.X t * y) := by
    intro t y
    have := hmove (Polynomial.C (MvPolynomial.X t)) 1 y
    rw [hXt, mul_one] at this
    exact this
  -- the map Φ from the tensor product to the quotient
  let iL : A →+* A ⊗[K] A := (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom
  let iR : A →+* A ⊗[K] A := (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A).toRingHom
  let mkQ : MvPolynomial σ (A ⊗[K] A) →+* MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f} :=
    Ideal.Quotient.mk _
  let g1 : MvPolynomial σ A →+* MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f} :=
    mkQ.comp (MvPolynomial.map iL)
  let g2 : MvPolynomial σ A →+* MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f} :=
    mkQ.comp (MvPolynomial.map iR)
  have hcomm : g1.comp (algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)) =
      g2.comp (algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, hsc, g1, g2, MvPolynomial.map_map]
      have h1 : iL.comp (algebraMap K A) = iR.comp (algebraMap K A) := by
        ext k
        change (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A) (algebraMap K A k) =
          (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A) (algebraMap K A k)
        rw [AlgHom.commutes, AlgHom.commutes]
      rw [h1]
    · simp only [RingHom.comp_apply, hX, g1, g2, mkQ]
      rw [Ideal.Quotient.eq]
      have : MvPolynomial.map iL (∑ t, MvPolynomial.C (v t) * MvPolynomial.X t) -
          MvPolynomial.map iR (∑ t, MvPolynomial.C (v t) * MvPolynomial.X t) = f := by
        simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, f, δ,
          ← Finset.sum_sub_distrib, ← sub_mul, map_sub]
        rfl
      rw [this]
      exact Ideal.subset_span rfl
  letI : Algebra (Polynomial (MvPolynomial σ K)) (MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f}) :=
    RingHom.toAlgebra' (g1.comp (algebraMap (Polynomial (MvPolynomial σ K)) (MvPolynomial σ A)))
      (fun _ _ => by exact mul_comm (G := MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f}) _ _)
  let g1' : MvPolynomial σ A →ₐ[Polynomial (MvPolynomial σ K)]
      MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f} :=
    { g1 with commutes' := fun s => rfl }
  let g2' : MvPolynomial σ A →ₐ[Polynomial (MvPolynomial σ K)]
      MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f} :=
    { g2 with commutes' := fun s => (RingHom.congr_fun hcomm s).symm }
  have := IsScalarTower.of_algebraMap_eq (R := Polynomial (MvPolynomial σ K))
    (S := Polynomial (MvPolynomial σ K)) (A := MvPolynomial σ A) (fun _ => rfl)
  have := IsScalarTower.of_algebraMap_eq (R := Polynomial (MvPolynomial σ K))
    (S := Polynomial (MvPolynomial σ K)) (A := MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f})
    (fun _ => rfl)
  let Φ := Algebra.TensorProduct.lift g1' g2' (fun x y => Commute.all (g1' x) (g2' y))
  -- the map Ψ back
  let α1 : A →ₐ[K] MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A :=
    (Algebra.TensorProduct.includeLeft (S := K)).comp
      (IsScalarTower.toAlgHom K A (MvPolynomial σ A))
  let α2r : A →+* MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A :=
    (Algebra.TensorProduct.includeRight :
      MvPolynomial σ A →ₐ[Polynomial (MvPolynomial σ K)]
        MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A).toRingHom.comp
      MvPolynomial.C
  let α2 : A →ₐ[K] MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A :=
    { α2r with
      commutes' := fun k => by
        change (1 : MvPolynomial σ A) ⊗ₜ[Polynomial (MvPolynomial σ K)]
          MvPolynomial.C (algebraMap K A k) = _
        rw [Algebra.TensorProduct.algebraMap_apply, MvPolynomial.algebraMap_apply]
        have := hmove (Polynomial.C (MvPolynomial.C k)) 1 1
        rw [hCk, mul_one] at this
        exact this.symm }
  let β : A ⊗[K] A →+* MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A :=
    (Algebra.TensorProduct.lift α1 α2 (fun x y => Commute.all (α1 x) (α2 y))).toRingHom
  have hβ : ∀ a b : A, β (a ⊗ₜ[K] b) =
      (MvPolynomial.C a ⊗ₜ[Polynomial (MvPolynomial σ K)] (1 : MvPolynomial σ A)) *
        ((1 : MvPolynomial σ A) ⊗ₜ[Polynomial (MvPolynomial σ K)] MvPolynomial.C b) := by
    intro a b; rfl
  let Ψ0 : MvPolynomial σ (A ⊗[K] A) →+*
      MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A :=
    MvPolynomial.eval₂Hom β
      (fun t => (MvPolynomial.X t : MvPolynomial σ A) ⊗ₜ[Polynomial (MvPolynomial σ K)]
        (1 : MvPolynomial σ A))
  have hΨ0f : Ψ0 f = 0 := by
    simp only [Ψ0, f, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', δ,
      map_sub, hβ, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sub_mul]
    simp only [hXt']
    rw [Finset.sum_sub_distrib, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum]
    simp_rw [mul_comm (MvPolynomial.X _ : MvPolynomial σ A) (MvPolynomial.C _)]
    rw [← hX, sub_eq_zero]
    simpa using hmove Polynomial.X 1 1
  let Ψ : MvPolynomial σ (A ⊗[K] A) ⧸ Ideal.span {f} →+*
      MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A :=
    Ideal.Quotient.lift (Ideal.span {f}) Ψ0 (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hΨ0f, mul_zero])
  have hΨg1 : ∀ p : MvPolynomial σ A, Ψ (g1 p) =
      p ⊗ₜ[Polynomial (MvPolynomial σ K)] (1 : MvPolynomial σ A) := by
    intro p
    have h : Ψ0.comp (MvPolynomial.map iL) =
        (Algebra.TensorProduct.includeLeftRingHom :
          MvPolynomial σ A →+* MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, MvPolynomial.map_C, Ψ0, MvPolynomial.eval₂Hom_C]
        change β (a ⊗ₜ[K] (1 : A)) = _
        rw [hβ, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
        rfl
      · intro t
        simp only [RingHom.comp_apply, MvPolynomial.map_X, Ψ0, MvPolynomial.eval₂Hom_X']
        rfl
    exact RingHom.congr_fun h p
  have hΨg2 : ∀ q : MvPolynomial σ A, Ψ (g2 q) =
      (1 : MvPolynomial σ A) ⊗ₜ[Polynomial (MvPolynomial σ K)] q := by
    intro q
    have h : Ψ0.comp (MvPolynomial.map iR) =
        (Algebra.TensorProduct.includeRight : MvPolynomial σ A →ₐ[Polynomial (MvPolynomial σ K)]
          MvPolynomial σ A ⊗[Polynomial (MvPolynomial σ K)] MvPolynomial σ A).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, MvPolynomial.map_C, Ψ0, MvPolynomial.eval₂Hom_C]
        change β ((1 : A) ⊗ₜ[K] a) = _
        rw [hβ, map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
        rfl
      · intro t
        simp only [RingHom.comp_apply, MvPolynomial.map_X, Ψ0, MvPolynomial.eval₂Hom_X']
        rw [hXt', mul_one]
        rfl
    exact RingHom.congr_fun h q
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul p q =>
      rw [Algebra.TensorProduct.lift_tmul, map_mul]
      change Ψ (g1 p) * Ψ (g2 q) = _
      rw [hΨg1, hΨg2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hinj : Function.Injective Φ := Function.LeftInverse.injective hΨΦ
  exact Function.Injective.isDomain Φ hinj
