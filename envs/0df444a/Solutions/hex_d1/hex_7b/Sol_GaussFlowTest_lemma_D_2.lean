-- Prove2me | solution 1 for GaussFlowTest.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:08:56.548571+00:00
-- url     : https://prove2.me/submissions/b4d21ed6-5219-44d3-b8d6-7fc9e90d3da3

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

open GaussFlowTest
open GaussTesting Asymptotics

/-- First-order optimality: along a curve in `T` through a closest target `g`, the derivative of
`t ↦ |⟨γ t, ψ⟩|²` vanishes at `0`, i.e. `Re (conj ⟨g, ψ⟩ ⟨w, ψ⟩) = 0`. -/
private lemma first_order {ι : Type*} (T : Set (Ell2 ι)) (ψ g w : Ell2 ι)
    (hclosest : ∀ g' ∈ T, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖)
    (γ : ℝ → Ell2 ι) (hγT : ∀ t, γ t ∈ T) (hγ0 : γ 0 = g) (hγd : HasDerivAt γ w 0) :
    (starRingEnd ℂ (inner ℂ g ψ) * inner ℂ w ψ).re = 0 := by
  have hh : HasDerivAt (fun t => inner ℂ (γ t) ψ) (inner ℂ w ψ) 0 := by
    have := hγd.inner ℂ (hasDerivAt_const (0 : ℝ) ψ)
    simpa using this
  have hf : HasDerivAt (fun t => ‖inner ℂ (γ t) ψ‖ ^ 2)
      (2 * inner ℝ (inner ℂ (γ 0) ψ) (inner ℂ w ψ)) 0 := hh.norm_sq
  have hmax : IsLocalMax (fun t => ‖inner ℂ (γ t) ψ‖ ^ 2) 0 := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    simp only [hγ0]
    exact pow_le_pow_left₀ (norm_nonneg _) (hclosest _ (hγT t)) 2
  have h0 := hmax.hasDerivAt_eq_zero hf
  rw [hγ0, Complex.inner, mul_comm (inner ℂ w ψ)] at h0
  linarith

theorem solution {ι : Type*} (T : Set (Ell2 ι)) (hT_unit : ∀ g ∈ T, ‖g‖ = 1)
    (hT_phase : ∀ g ∈ T, ∀ θ : ℝ, Complex.exp (θ * Complex.I) • g ∈ T)
    (ψ g η : Ell2 ι) (d : ℝ) (hg : g ∈ T) (hclosest : ∀ g' ∈ T, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖)
    (hd0 : 0 < d) (hd1 : d < 1) (hgη : inner ℂ g η = 0) (hη : ‖η‖ = 1)
    (hψ : ψ = ((Real.sqrt (1 - d ^ 2) : ℝ) : ℂ) • g + ((d : ℝ) : ℂ) • η)
    (v : Ell2 ι) (hgv : inner ℂ g v = 0)
    (hv : ∃ γ : ℝ → Ell2 ι, (∀ t, γ t ∈ T) ∧ γ 0 = g ∧ HasDerivAt γ v 0)
    (hiv : ∃ γ : ℝ → Ell2 ι, (∀ t, γ t ∈ T) ∧ γ 0 = g ∧ HasDerivAt γ (Complex.I • v) 0) :
    inner ℂ v η = 0 := by
  obtain ⟨γ₁, hγ₁T, hγ₁0, hγ₁d⟩ := hv
  obtain ⟨γ₂, hγ₂T, hγ₂0, hγ₂d⟩ := hiv
  have k1 := first_order T ψ g v hclosest γ₁ hγ₁T hγ₁0 hγ₁d
  have k2 := first_order T ψ g (Complex.I • v) hclosest γ₂ hγ₂T hγ₂0 hγ₂d
  set s : ℝ := Real.sqrt (1 - d ^ 2) with hs
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  have hgg : inner ℂ g g = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hT_unit g hg]; simp
  have hvg : inner ℂ v g = 0 := by
    rw [← inner_conj_symm, hgv]; simp
  -- ⟨g, ψ⟩ = s
  have hgψ : inner ℂ g ψ = (s : ℂ) := by
    rw [hψ, inner_add_right, inner_smul_right, inner_smul_right, hgg, hgη]; simp
  -- ⟨v, ψ⟩ = d ⟨v, η⟩
  have hvψ : inner ℂ v ψ = (d : ℂ) * inner ℂ v η := by
    rw [hψ, inner_add_right, inner_smul_right, inner_smul_right, hvg]; simp
  have hivψ : inner ℂ (Complex.I • v) ψ = -Complex.I * ((d : ℂ) * inner ℂ v η) := by
    rw [inner_smul_left, hvψ]; simp
  rw [hgψ, hvψ] at k1
  rw [hgψ, hivψ] at k2
  apply Complex.ext
  · simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at k1 ⊢
    have : s * d * (inner ℂ v η).re = 0 := by nlinarith
    have hsd : s * d ≠ 0 := by positivity
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hsd
    · exact h
  · simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, mul_zero, neg_zero, Complex.zero_im, zero_sub, one_mul, neg_mul,
      add_zero, zero_add] at k2 ⊢
    have : s * d * (inner ℂ v η).im = 0 := by nlinarith
    have hsd : s * d ≠ 0 := by positivity
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hsd
    · exact h
