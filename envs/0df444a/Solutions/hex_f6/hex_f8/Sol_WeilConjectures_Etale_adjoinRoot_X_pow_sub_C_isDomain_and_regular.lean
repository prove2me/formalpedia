-- Prove2me | solution 1 for WeilConjectures.Etale.adjoinRoot_X_pow_sub_C_isDomain_and_regular
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:20.956019+00:00
-- url     : https://prove2.me/submissions/bb6dd18b-7a31-4f37-80ac-6bbab9a2f2f4

import Mathlib
import Theorems.hex_a1.hex_9b.Thm_WeilConjectures_Etale_irreducible_X_pow_sub_C_of_isPrime_span
import Theorems.hex_f9.hex_69.Thm_WeilConjectures_Etale_prime_of_monic_irreducible_of_isIntegrallyClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.adjoinRoot_X_pow_sub_C_isDomain_and_regular`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing

namespace WeilConjectures.Etale

/-- $D[x]/(x^n-\varpi)$ is a domain, regular of dimension two at maximal ideals containing $x$ -/
theorem _root_.solution {D : Type} [CommRing D] [IsDomain D]
    [IsNoetherianRing D] [IsIntegrallyClosed D] (ϖ : D) (n : ℕ) (hn : 0 < n)
    (hprime : (Ideal.span {ϖ}).IsPrime) (h0 : ϖ ≠ 0) (hnmax : ¬ (Ideal.span {ϖ}).IsMaximal)
    (hgen : ∀ 𝔓 : Ideal D, 𝔓.IsPrime → ϖ ∈ 𝔓 → 𝔓 ≠ Ideal.span {ϖ} →
      𝔓.IsMaximal ∧ ∃ γ ∈ 𝔓, ∀ y ∈ 𝔓, ∃ u, u ∉ 𝔓 ∧ u * y ∈ Ideal.span {ϖ, γ})
    (f : D[X]) (hf : f = X ^ n - C ϖ) :
    IsDomain (AdjoinRoot f) ∧ ∀ (m : Ideal (AdjoinRoot f)) [m.IsMaximal],
      AdjoinRoot.root f ∈ m →
        IsRegularLocalRing (Localization.AtPrime m) ∧ ringKrullDim (Localization.AtPrime m) = 2 := by
  have hmonic : f.Monic := hf ▸ monic_X_pow_sub_C ϖ hn.ne'
  have hirr : Irreducible f := hf ▸ irreducible_X_pow_sub_C_of_isPrime_span ϖ n hn hprime h0
  haveI hdom : IsDomain (AdjoinRoot f) :=
    AdjoinRoot.isDomain_of_prime (prime_of_monic_irreducible_of_isIntegrallyClosed hmonic hirr)
  refine ⟨hdom, ?_⟩
  intro m hm hxm
  let x : AdjoinRoot f := AdjoinRoot.root f
  let of : D →+* AdjoinRoot f := AdjoinRoot.of f

  have hϖx : of ϖ = x ^ n := by
    have h : AdjoinRoot.mk f (X ^ n - C ϖ) = 0 := by
      rw [← hf]
      exact AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    exact h.symm

  have hdec : ∀ r : AdjoinRoot f, ∃ c s, r = of c + x * s := by
    intro r
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    refine ⟨p.coeff 0, AdjoinRoot.mk f p.divX, ?_⟩
    have h := congrArg (AdjoinRoot.mk f) (Polynomial.divX_mul_X_add p)
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
    rw [← h]
    ring

  let ev : AdjoinRoot f →+* D ⧸ Ideal.span {ϖ} :=
    AdjoinRoot.lift (Ideal.Quotient.mk (Ideal.span {ϖ})) 0 (by
      rw [hf, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, zero_pow hn.ne', zero_sub, neg_eq_zero,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self ϖ)
  have hevof : ∀ c, ev (of c) = Ideal.Quotient.mk _ c := fun c ↦ AdjoinRoot.lift_of _
  have hevx : ev x = 0 := AdjoinRoot.lift_root _
  have hker : RingHom.ker ev = Ideal.span {x} := by
    refine le_antisymm (fun r hr ↦ ?_) ?_
    · obtain ⟨c, s, rfl⟩ := hdec r
      rw [RingHom.mem_ker, map_add, map_mul, hevx, zero_mul, add_zero, hevof,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hr
      obtain ⟨d, rfl⟩ := hr
      rw [map_mul, hϖx]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self x) n hn))
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x))
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hevx
  haveI hxprime : (Ideal.span {x}).IsPrime := by
    haveI : IsDomain (D ⧸ Ideal.span {ϖ}) := (Ideal.Quotient.isDomain_iff_prime _).mpr hprime
    rw [← hker]
    exact RingHom.ker_isPrime ev
  let 𝔓 : Ideal D := m.comap of
  haveI h𝔓prime : 𝔓.IsPrime := Ideal.comap_isPrime _ _
  have hϖ𝔓 : ϖ ∈ 𝔓 := by
    change of ϖ ∈ m
    rw [hϖx]
    exact Ideal.pow_mem_of_mem _ hxm n hn
  have hofc : ∀ c s, of c + x * s ∈ m → c ∈ 𝔓 := by
    intro c s h
    have : of c = (of c + x * s) - x * s := by ring
    change of c ∈ m
    rw [this]
    exact Ideal.sub_mem _ h (Ideal.mul_mem_right _ _ hxm)
  have h𝔓ne : 𝔓 ≠ Ideal.span {ϖ} := by
    intro h𝔓
    apply hnmax
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hprime.ne_top ((Ideal.eq_top_iff_one _).mpr h1), fun J y hJ hy hyJ ↦ ?_⟩
    have hofy : of y ∉ m := fun h ↦ hy (h𝔓 ▸ (h : y ∈ 𝔓))
    obtain ⟨r, a, ha, hra⟩ := hm.exists_inv hofy
    obtain ⟨c, s, rfl⟩ := hdec r
    obtain ⟨c', s', rfl⟩ := hdec a
    have hc' : c' ∈ 𝔓 := hofc c' s' ha
    have hev := congrArg ev hra
    simp only [map_add, map_mul, hevof, hevx, zero_mul, add_zero, map_one] at hev
    rw [← map_mul, ← map_add, ← map_one (Ideal.Quotient.mk (Ideal.span {ϖ})),
      Ideal.Quotient.eq] at hev
    have h1 : (1 : D) = c * y + c' - (c * y + c' - 1) := by ring
    rw [h1]
    refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hyJ) (hJ (h𝔓 ▸ hc'))) (hJ hev)
  obtain ⟨-, γ, hγ, hgen'⟩ := hgen 𝔓 h𝔓prime hϖ𝔓 h𝔓ne

  let ι : AdjoinRoot f →+* Localization.AtPrime m := algebraMap _ _
  have hmaxL : maximalIdeal (Localization.AtPrime m) = Ideal.span {ι x, ι (of γ)} := by
    have h : Ideal.map ι m = maximalIdeal (Localization.AtPrime m) :=
      IsLocalization.AtPrime.map_eq_maximalIdeal m (Localization.AtPrime m)
    rw [← h]
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      obtain ⟨c, s, rfl⟩ := hdec r
      obtain ⟨u, hu, huc⟩ := hgen' c (hofc c s hr)
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp huc
      have hunit : IsUnit (ι (of u)) :=
        IsLocalization.map_units (Localization.AtPrime m) (⟨of u, hu⟩ : m.primeCompl)
      have e1 : ι (of u) * ι (of c) = ι (of a) * ι x ^ n + ι (of b) * ι (of γ) := by
        rw [← map_mul, ← map_mul, ← hab, map_add, map_mul, map_mul, hϖx, map_add, map_mul,
          map_mul, map_pow]
      have hx_mem : ι x ∈ Ideal.span {ι x, ι (of γ)} :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hγ_mem : ι (of γ) ∈ Ideal.span {ι x, ι (of γ)} :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have e2 : ι (of u) * ι (of c) ∈ Ideal.span {ι x, ι (of γ)} := by
        rw [e1]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hx_mem n hn))
          (Ideal.mul_mem_left _ _ hγ_mem)
      have e3 : ι (of c) ∈ Ideal.span {ι x, ι (of γ)} := by
        have : ι (of c) = ↑hunit.unit⁻¹ * (ι (of u) * ι (of c)) := by
          rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
        rw [this]
        exact Ideal.mul_mem_left _ _ e2
      rw [Ideal.mem_comap, map_add, map_mul]
      exact Ideal.add_mem _ e3 (Ideal.mul_mem_right _ _ hx_mem)
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact Ideal.mem_map_of_mem ι hxm
      · exact Ideal.mem_map_of_mem ι (hγ : of γ ∈ m)
  have hfin : (maximalIdeal (Localization.AtPrime m)).spanFinrank ≤ 2 := by
    rw [hmaxL]
    refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)) ?_
    exact le_trans (Set.ncard_insert_le _ _) (by rw [Set.ncard_singleton])

  have hmne : Ideal.span {x} ≠ m := by
    intro h
    apply h𝔓ne
    ext c
    change of c ∈ m ↔ _
    rw [← h, ← hker, RingHom.mem_ker, hevof, Ideal.Quotient.eq_zero_iff_mem]
  have hxne : (⊥ : Ideal (AdjoinRoot f)) ≠ Ideal.span {x} := by
    intro h
    have hx0 : x = 0 := by
      have := Ideal.mem_span_singleton_self x
      rwa [← h, Ideal.mem_bot] at this
    apply h0
    have h1 : of ϖ = 0 := by rw [hϖx, hx0, zero_pow hn.ne']
    exact (AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [hf, degree_X_pow_sub_C hn]; exact_mod_cast hn.ne')) (h1.trans (map_zero _).symm)
  haveI : (⊥ : Ideal (AdjoinRoot f)).IsPrime := Ideal.isPrime_bot
  have hlt1 : (⊥ : Ideal (AdjoinRoot f)).height < (Ideal.span {x}).height :=
    Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne bot_le hxne)
  have hlt2 : (Ideal.span {x}).height < m.height :=
    Ideal.height_strict_mono_of_isPrime
      (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hxm) hmne)
  have hge : (2 : ℕ∞) ≤ m.height := by
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {x}).height := Order.one_le_iff_pos.mpr (pos_of_gt hlt1)
    have h2 : (Ideal.span {x}).height + 1 ≤ m.height := Order.add_one_le_of_lt hlt2
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ (Ideal.span {x}).height + 1 := by gcongr
      _ ≤ m.height := h2
  have hdim : ringKrullDim (Localization.AtPrime m) = m.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
  have hle : ringKrullDim (Localization.AtPrime m) ≤ 2 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    have h1 := Ideal.height_le_spanFinrank (maximalIdeal (Localization.AtPrime m))
      (Ideal.IsPrime.ne_top inferInstance)
    have h2 : ((maximalIdeal (Localization.AtPrime m)).spanFinrank : ℕ∞) ≤ 2 := by
      exact_mod_cast hfin
    have h3 := WithBot.coe_le_coe.mpr (le_trans h1 h2)
    simpa using h3
  have heq : ringKrullDim (Localization.AtPrime m) = 2 := by
    refine le_antisymm hle ?_
    rw [hdim]
    have h3 := WithBot.coe_le_coe.mpr hge
    simpa using h3
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, heq⟩
  rw [heq]
  exact_mod_cast hfin

end WeilConjectures.Etale
end

end
