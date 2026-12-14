-- Prove2me | solution 1 for OAI.MaximalSeshadri.Geometry.Surface.etale_cancel_power
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:44:54.86467+00:00
-- url     : https://prove2.me/submissions/63c5a1bb-7257-4ab2-acec-82a136717e17

import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI OAI.MaximalSeshadri.Geometry OAI.MaximalSeshadri.Frames
  OAI.MaximalSeshadri.ProjectiveBertini

namespace P2M_df04ed9e

open MvPolynomial

theorem mem_pow_iff_order {σ K : Type*} [Field K] (j : ℕ) (p : MvPolynomial σ K) :
    p ∈ idealOfVars σ K ^ j ↔ (j : ℕ∞) ≤ MvPowerSeries.order (p : MvPowerSeries σ K) := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [MvPolynomial.coeff_coe]
    exact h d hd
  · intro h d hd
    rw [← MvPolynomial.coeff_coe]
    apply MvPowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast hd) h

theorem PL0 {σ K : Type*} [Field K] (p q : MvPolynomial σ K) (n m : ℕ)
    (hp : p ∉ idealOfVars σ K ^ (m+1)) (hpq : p * q ∈ idealOfVars σ K ^ n) :
    q ∈ idealOfVars σ K ^ (n - m) := by
  rw [mem_pow_iff_order] at hp hpq ⊢
  rw [MvPolynomial.coe_mul, MvPowerSeries.order_mul] at hpq
  push Not at hp
  set A := MvPowerSeries.order (p : MvPowerSeries σ K)
  set B := MvPowerSeries.order (q : MvPowerSeries σ K)
  have hA : A ≠ ⊤ := ne_top_of_lt hp
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hA
  rcases eq_or_ne B ⊤ with hB | hB
  · rw [hB]; exact le_top
  · obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hB
    rw [← ha, ← hb] at hpq
    rw [← ha] at hp
    rw [← hb]
    norm_cast at hpq hp ⊢
    omega

theorem mem_idealOfVars_iff {σ K : Type*} [Field K] (x : MvPolynomial σ K) :
    x ∈ idealOfVars σ K ↔ constantCoeff x = 0 := by
  have := mem_pow_idealOfVars_iff' 1 x
  rw [pow_one] at this
  rw [this]
  constructor
  · intro h
    have := h 0 (by simp)
    rw [constantCoeff_eq]
    exact this
  · intro h d hd
    have : d = 0 := by
      have : Finsupp.degree d = 0 := by omega
      exact (Finsupp.degree_eq_zero_iff d).mp this
    subst this
    rw [constantCoeff_eq] at h
    exact h

theorem PL {σ K : Type*} [Field K] (c : σ → K) (p q : MvPolynomial σ K) (n m : ℕ)
    (hp : p ∉ (RingHom.ker (MvPolynomial.eval c))^(m+1))
    (hpq : p * q ∈ (RingHom.ker (MvPolynomial.eval c))^n) :
    q ∈ (RingHom.ker (MvPolynomial.eval c))^(n - m) := by
  set 𝔫 := RingHom.ker (MvPolynomial.eval c) with h𝔫
  let τ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval (fun i => X i + C (c i))
  let τ' : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval (fun i => X i - C (c i))
  have hττ : ∀ x, τ' (τ x) = x := by
    intro x
    have : τ'.comp τ = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [τ, τ']
    exact AlgHom.congr_fun this x
  have hcτ : ∀ x, constantCoeff (τ x) = MvPolynomial.eval c x := by
    intro x
    have : (constantCoeff : MvPolynomial σ K →+* K).comp (τ : MvPolynomial σ K →+* _) =
        MvPolynomial.eval c := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [τ]
      · intro i; simp [τ]
    exact RingHom.congr_fun this x
  have hcτ' : ∀ x, MvPolynomial.eval c (τ' x) = constantCoeff x := by
    intro x
    have : (MvPolynomial.eval c).comp (τ' : MvPolynomial σ K →+* _) =
        (constantCoeff : MvPolynomial σ K →+* K) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [τ']
      · intro i; simp [τ']
    exact RingHom.congr_fun this x
  have hτ : 𝔫.map (τ : MvPolynomial σ K →+* MvPolynomial σ K) ≤ idealOfVars σ K := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_idealOfVars_iff]
    change constantCoeff (τ x) = 0
    rw [hcτ]
    exact hx
  have hτ' : (idealOfVars σ K).map (τ' : MvPolynomial σ K →+* MvPolynomial σ K) ≤ 𝔫 := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    rw [mem_idealOfVars_iff] at hx
    change MvPolynomial.eval c (τ' x) = 0
    rw [hcτ']
    exact hx
  have fwd : ∀ j x, x ∈ 𝔫^j → τ x ∈ idealOfVars σ K ^ j := by
    intro j x hx
    have : (𝔫^j).map (τ : MvPolynomial σ K →+* MvPolynomial σ K) ≤ idealOfVars σ K ^ j := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hτ j
    exact this (Ideal.mem_map_of_mem _ hx)
  have bwd : ∀ j x, τ x ∈ idealOfVars σ K ^ j → x ∈ 𝔫^j := by
    intro j x hx
    have : (idealOfVars σ K ^ j).map (τ' : MvPolynomial σ K →+* MvPolynomial σ K) ≤ 𝔫 ^ j := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hτ' j
    have := this (Ideal.mem_map_of_mem _ hx)
    rwa [show (τ' : MvPolynomial σ K →+* MvPolynomial σ K) (τ x) = x from hττ x] at this
  apply bwd
  apply PL0 (τ p) (τ q) n m
  · intro h; exact hp (bwd _ _ h)
  · rw [← map_mul]; exact fwd _ _ hpq

theorem key {K R σ : Type*} [Field K] [CommRing R] (k : K →+* R) (t : σ → R)
    (het : (MvPolynomial.eval₂Hom k t).Etale)
    (ρ : R →+* K) (hρ : ∀ z, ρ (k z) = z)
    (a b : R) (n m : ℕ)
    (ha : a ∉ (RingHom.ker ρ)^(m+1)) (hab : a*b ∈ (RingHom.ker ρ)^n) :
    b ∈ (RingHom.ker ρ)^(n-m) := by
  classical
  let φ : MvPolynomial σ K →+* R := MvPolynomial.eval₂Hom k t
  let _ : Algebra (MvPolynomial σ K) R := φ.toAlgebra
  have : Algebra.Etale (MvPolynomial σ K) R := het
  let c : σ → K := fun i => ρ (t i)
  have hρφ : ∀ p, ρ (φ p) = MvPolynomial.eval c p := by
    intro p
    have : ρ.comp φ = MvPolynomial.eval c := by
      apply MvPolynomial.ringHom_ext
      · intro z; simp [φ, hρ]
      · intro i; simp [φ, c]
    exact RingHom.congr_fun this p
  have halg : ∀ p, algebraMap (MvPolynomial σ K) R p = φ p := fun p => rfl
  set 𝔫 := RingHom.ker (MvPolynomial.eval c) with h𝔫
  set 𝔪 := RingHom.ker ρ with h𝔪
  have hφ𝔫 : ∀ p ∈ 𝔫, φ p ∈ 𝔪 := by
    intro p hp
    rw [h𝔪, RingHom.mem_ker, hρφ]
    exact hp
  have hφ𝔫j : ∀ j, ∀ p ∈ 𝔫 ^ j, φ p ∈ 𝔪 ^ j := by
    intro j p hp
    have h1 : 𝔫.map φ ≤ 𝔪 := by
      rw [Ideal.map_le_iff_le_comap]; intro p hp; exact hφ𝔫 p hp
    have : (𝔫 ^ j).map φ ≤ 𝔪 ^ j := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono h1 j
    exact this (Ideal.mem_map_of_mem _ hp)
  set N := n + m + 1 with hN
  have hN0 : N ≠ 0 := by omega
  let I : Ideal (MvPolynomial σ K ⧸ 𝔫 ^ N) := 𝔫.map (Ideal.Quotient.mk (𝔫 ^ N))
  have hInil : IsNilpotent I := by
    refine ⟨N, ?_⟩
    change (𝔫.map (Ideal.Quotient.mk (𝔫 ^ N))) ^ N = ⊥
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hmk2 : ∀ x, algebraMap (MvPolynomial σ K) ((MvPolynomial σ K ⧸ 𝔫 ^ N) ⧸ I) x =
      Ideal.Quotient.mk I (Ideal.Quotient.mk (𝔫 ^ N) x) := fun x => rfl
  let g : R →ₐ[MvPolynomial σ K] (MvPolynomial σ K ⧸ 𝔫 ^ N) ⧸ I :=
    { toRingHom := (algebraMap (MvPolynomial σ K) ((MvPolynomial σ K ⧸ 𝔫 ^ N) ⧸ I)).comp
        ((MvPolynomial.C : K →+* MvPolynomial σ K).comp ρ)
      commutes' := by
        intro p
        change algebraMap (MvPolynomial σ K) ((MvPolynomial σ K ⧸ 𝔫 ^ N) ⧸ I)
          (MvPolynomial.C (ρ (φ p))) =
            algebraMap (MvPolynomial σ K) ((MvPolynomial σ K ⧸ 𝔫 ^ N) ⧸ I) p
        rw [hρφ, hmk2, hmk2, Ideal.Quotient.eq, ← map_sub]
        apply Ideal.mem_map_of_mem
        rw [h𝔫, RingHom.mem_ker]
        simp }
  let ψ : R →ₐ[MvPolynomial σ K] MvPolynomial σ K ⧸ 𝔫 ^ N :=
    Algebra.FormallySmooth.lift I hInil g
  have hψφ : ∀ p, ψ (φ p) = Ideal.Quotient.mk (𝔫 ^ N) p := by
    intro p
    rw [← halg, ψ.commutes, Ideal.Quotient.algebraMap_eq]
  have hψρ : ∀ x p, ψ x = Ideal.Quotient.mk (𝔫 ^ N) p → MvPolynomial.eval c p = ρ x := by
    intro x p hxp
    have h1 := Algebra.FormallySmooth.mk_lift I hInil g x
    change Ideal.Quotient.mk I (ψ x) = g x at h1
    rw [hxp] at h1
    change Ideal.Quotient.mk I (Ideal.Quotient.mk (𝔫 ^ N) p) =
      algebraMap (MvPolynomial σ K) ((MvPolynomial σ K ⧸ 𝔫 ^ N) ⧸ I)
        (MvPolynomial.C (ρ x)) at h1
    rw [hmk2, Ideal.Quotient.eq, ← map_sub] at h1
    rw [Ideal.mem_quotient_iff_mem (Ideal.pow_le_self hN0)] at h1
    rw [h𝔫, RingHom.mem_ker, map_sub, MvPolynomial.eval_C, sub_eq_zero] at h1
    exact h1
  have hψ𝔪 : ∀ x ∈ 𝔪, ψ x ∈ I := by
    intro x hx
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (ψ x)
    rw [← hp]
    apply Ideal.mem_map_of_mem
    rw [h𝔫, RingHom.mem_ker, hψρ x p hp.symm]
    exact hx
  have hι : 𝔫 ^ N ≤ (𝔪 ^ N).comap (Algebra.ofId (MvPolynomial σ K) R) := by
    intro p hp
    rw [Ideal.mem_comap]
    exact hφ𝔫j N p hp
  let ι : MvPolynomial σ K ⧸ 𝔫 ^ N →ₐ[MvPolynomial σ K] R ⧸ 𝔪 ^ N :=
    Ideal.quotientMapₐ (𝔪 ^ N) (Algebra.ofId (MvPolynomial σ K) R) hι
  have hιmk : ∀ p, ι (Ideal.Quotient.mk (𝔫 ^ N) p) = Ideal.Quotient.mk (𝔪 ^ N) (φ p) := by
    intro p; rfl
  let J : Ideal (R ⧸ 𝔪 ^ N) := 𝔪.map (Ideal.Quotient.mk (𝔪 ^ N))
  have hJnil : IsNilpotent J := by
    refine ⟨N, ?_⟩
    change (𝔪.map (Ideal.Quotient.mk (𝔪 ^ N))) ^ N = ⊥
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have huniq : Ideal.Quotient.mkₐ (MvPolynomial σ K) (𝔪 ^ N) = ι.comp ψ := by
    apply Algebra.FormallyUnramified.ext J hJnil
    intro x
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (ψ x)
    rw [AlgHom.comp_apply, ← hp, hιmk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, ← map_sub]
    apply Ideal.mem_map_of_mem
    rw [h𝔪, RingHom.mem_ker, map_sub, hρφ, hψρ x p hp.symm, sub_self]
  have hker : ∀ x, ψ x = 0 → x ∈ 𝔪 ^ N := by
    intro x hx
    have := AlgHom.congr_fun huniq x
    rw [AlgHom.comp_apply, hx, map_zero, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have transfer : ∀ j ≤ N, ∀ x p, ψ x = Ideal.Quotient.mk (𝔫 ^ N) p →
      (x ∈ 𝔪 ^ j ↔ p ∈ 𝔫 ^ j) := by
    intro j hj x p hxp
    constructor
    · intro hx
      have h1 : 𝔪.map ψ ≤ I := by
        rw [Ideal.map_le_iff_le_comap]; intro y hy; exact hψ𝔪 y hy
      have h2 : (𝔪 ^ j).map ψ ≤ (𝔫 ^ j).map (Ideal.Quotient.mk (𝔫 ^ N)) := by
        rw [Ideal.map_pow, Ideal.map_pow]; exact Ideal.pow_right_mono h1 j
      have h3 := h2 (Ideal.mem_map_of_mem ψ hx)
      rw [hxp, Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right hj)] at h3
      exact h3
    · intro hp
      have h1 : ψ (x - φ p) = 0 := by rw [map_sub, hxp, hψφ, sub_self]
      have h2 := hker _ h1
      have h3 : x - φ p ∈ 𝔪 ^ j := Ideal.pow_le_pow_right hj h2
      have h4 := hφ𝔫j j p hp
      have := Ideal.add_mem _ h3 h4
      simpa using this
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (ψ a)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (ψ b)
  have hpq : ψ (a * b) = Ideal.Quotient.mk (𝔫 ^ N) (p * q) := by
    rw [map_mul, map_mul, ← hp, ← hq]
  rw [transfer (n - m) (by omega) b q hq.symm]
  apply PL c p q n m
  · intro h
    exact ha ((transfer (m+1) (by omega) a p hp.symm).mpr h)
  · exact (transfer n (by omega) (a * b) (p * q) hpq).mp hab

end P2M_df04ed9e

theorem solution (S : Surface) (U : S.scheme.affineOpens)
    (t : Fin 2 → Γ(S.scheme,U.1))
    (het : (MvPolynomial.eval₂Hom (openScalars S.structureMap U.1) t).Etale)
    (ρ : letI := (openScalars S.structureMap U.1).toAlgebra;
      Γ(S.scheme,U.1) →ₐ[ℂ] ℂ)
    (a b : Γ(S.scheme,U.1)) (n m : ℕ)
    (ha : a ∉ (RingHom.ker ρ)^(m+1)) (hab : a*b ∈ (RingHom.ker ρ)^n) :
    b ∈ (RingHom.ker ρ)^(n-m) := by
  letI := (openScalars S.structureMap U.1).toAlgebra
  exact P2M_df04ed9e.key (openScalars S.structureMap U.1) t het ρ.toRingHom
    (fun z => ρ.commutes z) a b n m ha hab
