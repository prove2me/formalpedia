-- Prove2me | solution 1 for LefebvreVariations.super_resolution_discrete_single_spike
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-30T10:15:10.562355+00:00
-- url     : https://prove2.me/submissions/284339ca-d3bd-4359-bb8e-3373436bbc44

import Mathlib
import Definitions.hex_18.hex_69.Def_SuperResolution_Basic

set_option autoImplicit false

open SuperResolution

namespace SRAux

/-- A unit complex number with real part `1` is `1`; more generally `z.re = ‖z‖` forces
`z = ‖z‖`. -/
theorem eq_of_re_eq_norm (z : ℂ) (h : z.re = ‖z‖) : z = ((‖z‖ : ℝ) : ℂ) := by
  have hsq := Complex.sq_norm z
  rw [Complex.normSq_apply, ← h] at hsq
  have him : z.im * z.im = 0 := by nlinarith
  apply Complex.ext
  · rw [Complex.ofReal_re, h]
  · rw [Complex.ofReal_im]
    exact mul_self_eq_zero.1 him

/-- The core: if `y` has the same zeroth and first "Fourier coefficients" as the single spike
`a δ_s` and no larger `ℓ¹` norm, then `y` is that spike. -/
theorem core {ι : Type} [Fintype ι] [DecidableEq ι] (y E : ι → ℂ) (hE : ∀ t, ‖E t‖ = 1)
    (hinj : Function.Injective E) (s : ι) (a : ℂ) (h0 : ∑ t, y t = a)
    (h1 : ∑ t, y t * E t = a * E s) (hle : ∑ t, ‖y t‖ ≤ ‖a‖) :
    ∀ t, y t = if t = s then a else 0 := by
  by_cases ha : a = 0
  · subst ha
    have hnn : ∀ t ∈ (Finset.univ : Finset ι), 0 ≤ ‖y t‖ := fun t _ => norm_nonneg _
    have hs0 : ∑ t, ‖y t‖ = 0 :=
      le_antisymm (by simpa using hle) (Finset.sum_nonneg hnn)
    intro t
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs0 t (Finset.mem_univ t)
    have : y t = 0 := norm_eq_zero.1 hz
    rw [this]
    split_ifs <;> rfl
  · have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hnaC : ((‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hna.ne'
    -- the phase `c` with `c a = ‖a‖`
    obtain ⟨c, hca⟩ : ∃ c : ℂ, c * a = ((‖a‖ : ℝ) : ℂ) :=
      ⟨((‖a‖ : ℝ) : ℂ) / a, div_mul_cancel₀ _ ha⟩
    have hc : ‖c‖ = 1 := by
      have h := congrArg norm hca
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hna.le] at h
      exact mul_right_cancel₀ hna.ne' (by rw [h, one_mul])
    have hnorm : ∀ t, ‖c * y t‖ = ‖y t‖ := by
      intro t
      rw [norm_mul, hc, one_mul]
    have hsumre : ∑ t, (c * y t).re = ‖a‖ := by
      rw [← Complex.re_sum, ← Finset.mul_sum, h0, hca, Complex.ofReal_re]
    -- equality in the triangle inequality: every `c y_t` is a nonnegative real
    have hnn : ∀ t ∈ (Finset.univ : Finset ι), 0 ≤ ‖y t‖ - (c * y t).re := by
      intro t _
      have := Complex.re_le_norm (c * y t)
      rw [hnorm t] at this
      linarith
    have hs0 : ∑ t, (‖y t‖ - (c * y t).re) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg hnn)
      rw [Finset.sum_sub_distrib, hsumre]
      linarith
    have hre : ∀ t, (c * y t).re = ‖y t‖ := by
      intro t
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs0 t (Finset.mem_univ t)
      linarith
    have hcy : ∀ t, c * y t = ((‖y t‖ : ℝ) : ℂ) := by
      intro t
      have := eq_of_re_eq_norm (c * y t) (by rw [hre t, hnorm t])
      rwa [hnorm t] at this
    have hsumr : ∑ t, ‖y t‖ = ‖a‖ := by
      rw [← hsumre]
      exact Finset.sum_congr rfl fun t _ => (hre t).symm
    -- the first coefficient
    obtain ⟨F, hF⟩ : ∃ F : ℂ, E s * F = 1 := by
      have hEs : E s ≠ 0 := by
        intro h
        have := hE s
        rw [h, norm_zero] at this
        exact zero_ne_one this
      exact ⟨(E s)⁻¹, mul_inv_cancel₀ hEs⟩
    have hFn : ‖F‖ = 1 := by
      have h := congrArg norm hF
      rw [norm_mul, hE s, one_mul, norm_one] at h
      exact h
    have hw : ∀ t, ‖E t * F‖ = 1 := by
      intro t
      rw [norm_mul, hE t, hFn, one_mul]
    have hsum1 : ∑ t, ((‖y t‖ : ℝ) : ℂ) * (E t * F) = ((‖a‖ : ℝ) : ℂ) := by
      have e : ∑ t, ((‖y t‖ : ℝ) : ℂ) * (E t * F) = c * F * ∑ t, y t * E t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← hcy t]
        ring
      rw [e, h1]
      calc c * F * (a * E s) = (c * a) * (E s * F) := by ring
        _ = ((‖a‖ : ℝ) : ℂ) := by rw [hca, hF, mul_one]
    have hsum1re : ∑ t, ‖y t‖ * (E t * F).re = ‖a‖ := by
      have h := congrArg Complex.re hsum1
      rw [Complex.re_sum, Complex.ofReal_re] at h
      rw [← h]
      exact Finset.sum_congr rfl fun t _ => (Complex.re_ofReal_mul _ _).symm
    have hnn2 : ∀ t ∈ (Finset.univ : Finset ι), 0 ≤ ‖y t‖ * (1 - (E t * F).re) := by
      intro t _
      have := Complex.re_le_norm (E t * F)
      rw [hw t] at this
      exact mul_nonneg (norm_nonneg _) (by linarith)
    have hs2 : ∑ t, ‖y t‖ * (1 - (E t * F).re) = 0 := by
      have e : ∑ t, ‖y t‖ * (1 - (E t * F).re) =
          ∑ t, ‖y t‖ - ∑ t, ‖y t‖ * (E t * F).re := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [e, hsumr, hsum1re, sub_self]
    have hne : ∀ t, t ≠ s → y t = 0 := by
      intro t hts
      by_contra hy
      have hyn : ‖y t‖ ≠ 0 := norm_ne_zero_iff.2 hy
      have hprod := (Finset.sum_eq_zero_iff_of_nonneg hnn2).1 hs2 t (Finset.mem_univ t)
      have hre1 : (E t * F).re = 1 := by
        rcases mul_eq_zero.1 hprod with h | h
        · exact absurd h hyn
        · linarith
      have h1' := eq_of_re_eq_norm (E t * F) (by rw [hre1, hw t])
      rw [hw t, Complex.ofReal_one] at h1'
      have hFne : F ≠ 0 := by
        intro h
        rw [h, norm_zero] at hFn
        exact zero_ne_one hFn
      have hEq : E t = E s := mul_right_cancel₀ hFne (by rw [h1', hF])
      exact hts (hinj hEq)
    intro t
    by_cases hts : t = s
    · subst hts
      rw [if_pos rfl, ← h0]
      exact (Finset.sum_eq_single t (fun u _ hu => hne u hu)
        (fun h => absurd (Finset.mem_univ t) h)).symm
    · rw [if_neg hts]
      exact hne t hts

/-- The exponentials `e^{-2πi t/N}`. -/
noncomputable def E (N : ℕ) (t : Fin N) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((t : ℕ) : ℂ) / N))

theorem norm_E (N : ℕ) (t : Fin N) : ‖E N t‖ = 1 := by
  unfold E
  have e : -(2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((t : ℕ) : ℂ) / (N : ℂ)) =
      ((-(2 * Real.pi * ((t : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

theorem E_injective (N : ℕ) : Function.Injective (E N) := by
  intro t t' h
  have hN : 0 < N := Nat.pos_of_ne_zero (by
    rintro rfl
    exact t.elim0)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold E at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h2 := congrArg (fun z : ℂ => z * (N : ℂ)) hn
  rw [neg_mul, div_mul_cancel₀ _ hN0, add_mul, neg_mul, div_mul_cancel₀ _ hN0] at h2
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 : (((t' : ℕ) : ℂ) - ((t : ℕ) : ℂ)) = (n : ℂ) * (N : ℂ) := by
    apply mul_left_cancel₀ hpi
    push_cast at h2
    linear_combination h2
  have h4 : (((t' : ℕ) : ℤ) - ((t : ℕ) : ℤ)) = n * (N : ℤ) := by exact_mod_cast h3
  have ht := t.2
  have ht' := t'.2
  have hz : (((t' : ℕ) : ℤ) - ((t : ℕ) : ℤ)) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ))
    · exact ⟨n, by rw [h4, mul_comm]⟩
    · rw [abs_lt]
      constructor <;> omega
  apply Fin.ext
  omega

end SRAux

open SRAux in
theorem solution (N fc : ℕ) (hfc : 128 ≤ fc) (x : Fin N → ℂ)
    (hx : (gridSupport x).card ≤ 1) (x' : Fin N → ℂ)
    (hx' : ∀ k : ℤ, |k| ≤ fc → partialFourier x' k = partialFourier x k) (hne : x' ≠ x) :
    l1norm x < l1norm x' := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    exact absurd (funext fun t => t.elim0) hne
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- the spike location
  obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.1 hx
  have hxs : ∀ t, t ≠ s → x t = 0 := by
    intro t hts
    by_contra hxt
    have hmem : t ∈ gridSupport x := by
      simp only [gridSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxt
    exact hts (Finset.mem_singleton.1 (hs hmem))
  by_contra hlt
  rw [not_lt] at hlt
  apply hne
  -- the three facts about `x`
  have hl1 : l1norm x = ‖x s‖ := by
    unfold l1norm
    exact Finset.sum_eq_single s (fun t _ ht => by rw [hxs t ht, norm_zero])
      (fun h => absurd (Finset.mem_univ s) h)
  have hk0 : ∑ t, x' t = x s := by
    have h := hx' 0 (by simp)
    simp only [partialFourier, Int.cast_zero, mul_zero, zero_mul, zero_div, neg_zero,
      Complex.exp_zero, mul_one] at h
    rw [h]
    exact Finset.sum_eq_single s (fun t _ ht => hxs t ht)
      (fun h => absurd (Finset.mem_univ s) h)
  have hk1 : ∑ t, x' t * E N t = x s * E N s := by
    have h := hx' 1 (by
      rw [abs_one]
      exact_mod_cast (by omega : 1 ≤ fc))
    have e : ∀ z : Fin N → ℂ, partialFourier z 1 = ∑ t, z t * E N t := fun z => rfl
    rw [e, e] at h
    rw [h]
    exact Finset.sum_eq_single s (fun t _ ht => by rw [hxs t ht, zero_mul])
      (fun h => absurd (Finset.mem_univ s) h)
  have hle : ∑ t, ‖x' t‖ ≤ ‖x s‖ := by
    rw [← hl1]
    exact hlt
  have hall := core x' (E N) (norm_E N) (E_injective N) s (x s) hk0 hk1 hle
  funext t
  rw [hall t]
  split_ifs with hts
  · rw [hts]
  · exact (hxs t hts).symm


