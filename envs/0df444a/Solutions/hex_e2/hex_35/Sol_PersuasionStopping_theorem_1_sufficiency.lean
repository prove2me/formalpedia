-- Prove2me | solution 1 for PersuasionStopping.theorem_1_sufficiency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:47:07.28442+00:00
-- url     : https://prove2.me/submissions/226d703e-d495-4832-bb80-514cc4c90a33

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open PersuasionStopping

namespace T1S

/-- Fubini for the continuation integrals. -/
lemma fub {X : Type} [MeasurableSpace X] (Λ : Measure ℝ) [IsFiniteMeasure Λ] (ν : Measure X)
    [IsFiniteMeasure ν] (τ : X → ℝ) (hτ : Measurable τ) (φ : ℝ → ℝ) (hφ : Integrable φ Λ)
    (ψ : X → ℝ) (hψ : Integrable ψ ν) :
    Integrable (fun t => φ t * ∫ p in {p | t < τ p}, ψ p ∂ν) Λ ∧
    Integrable (fun p => ψ p * ∫ s in Iio (τ p), φ s ∂Λ) ν ∧
    ∫ t, φ t * (∫ p in {p | t < τ p}, ψ p ∂ν) ∂Λ = ∫ p, ψ p * (∫ s in Iio (τ p), φ s ∂Λ) ∂ν := by
  set F : ℝ → X → ℝ := fun t p => {z : ℝ × X | z.1 < τ z.2}.indicator
    (fun z => φ z.1 * ψ z.2) (t, p) with hFdef
  have hS : MeasurableSet {z : ℝ × X | z.1 < τ z.2} :=
    measurableSet_lt measurable_fst (hτ.comp measurable_snd)
  have hF : Integrable (Function.uncurry F) (Λ.prod ν) := by
    have h1 : Function.uncurry F = {z : ℝ × X | z.1 < τ z.2}.indicator (fun z => φ z.1 * ψ z.2) := by
      funext z; rfl
    rw [h1]; exact (hφ.mul_prod hψ).indicator hS
  have hL : ∀ t, ∫ p, F t p ∂ν = φ t * ∫ p in {p | t < τ p}, ψ p ∂ν := by
    intro t
    have hm : MeasurableSet {p | t < τ p} := measurableSet_lt measurable_const hτ
    have : (fun p => F t p) = {p | t < τ p}.indicator (fun p => φ t * ψ p) := by
      funext p; simp only [hFdef, Set.indicator, Set.mem_ofPred_eq]
    rw [this, integral_indicator hm, integral_const_mul]
  have hR : ∀ p, ∫ t, F t p ∂Λ = ψ p * ∫ s in Iio (τ p), φ s ∂Λ := by
    intro p
    have : (fun t => F t p) = (Iio (τ p)).indicator (fun t => φ t * ψ p) := by
      funext t; simp only [hFdef, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iio]
    rw [this, integral_indicator measurableSet_Iio, integral_mul_const, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · have := hF.integral_prod_left
    simp only [Function.uncurry_apply_pair] at this
    simpa only [hL] using this
  · have := hF.integral_prod_right
    simp only [Function.uncurry_apply_pair] at this
    simpa only [hR] using this
  · have := integral_integral_swap hF
    simp only [hL, hR] at this
    exact this

variable {Θ : Type} [Fintype Θ] [DecidableEq Θ]

lemma ae_D (M : Model Θ) {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) :
    ∀ᵐ p ∂f, p ∈ M.D := by
  rw [ae_iff]; exact hf.2.1

lemma coord_bd (M : Model Θ) {p : (Θ → ℝ) × ℝ} (hp : p ∈ M.D) (θ : Θ) :
    0 ≤ p.1 θ ∧ p.1 θ ≤ 1 := by
  obtain ⟨h0, h1⟩ := hp.1
  refine ⟨h0 θ, ?_⟩
  rw [← h1]
  exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ θ)

lemma integrable_bdd (M : Model Θ) {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f)
    (g : (Θ → ℝ) × ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ p ∈ M.D, |g p| ≤ C) :
    Integrable g f := by
  haveI := hf.1
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_D M hf] with p hp
  simpa [Real.norm_eq_abs] using hC p hp

lemma integrable_U (M : Model Θ) (hM : M.Standing) {f : Measure ((Θ → ℝ) × ℝ)}
    (hf : M.InDeltaMu0 f) : Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2) f := by
  obtain ⟨C, hC⟩ := hM.U_bdd
  exact integrable_bdd M hf _ hM.U_meas C hC

lemma integrable_V (M : Model Θ) (hM : M.Standing) {f : Measure ((Θ → ℝ) × ℝ)}
    (hf : M.InDeltaMu0 f) : Integrable (fun p : (Θ → ℝ) × ℝ => M.V p.1 p.2) f := by
  obtain ⟨C, hC⟩ := hM.V_bdd
  exact integrable_bdd M hf _ hM.V_meas C hC

lemma integrable_coord (M : Model Θ) {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) (θ : Θ) :
    Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) f := by
  refine integrable_bdd M hf _ (by fun_prop) 1 (fun p hp => ?_)
  have := coord_bd M hp θ
  rw [abs_le]; constructor <;> linarith

lemma contBelief_nonneg (M : Model Θ) {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) (t : ℝ)
    (θ : Θ) : 0 ≤ contBelief f t θ := by
  unfold contBelief
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (ae_D M hf)] with p hp
  exact (coord_bd M hp θ).1

lemma Uhom_zero (M : Model Θ) (t : ℝ) : M.Uhom 0 t = 0 := by
  simp [Model.Uhom]

lemma Uhom_two (M : Model Θ) (x : Θ → ℝ) (t : ℝ) : M.Uhom ((2 : ℝ) • x) t = 2 * M.Uhom x t := by
  unfold Model.Uhom
  have hs : ∑ θ, ((2 : ℝ) • x) θ = 2 * ∑ θ, x θ := by
    simp [Finset.mul_sum]
  rw [hs]
  by_cases h : ∑ θ, x θ = 0
  · simp [h]
  · have h2 : (2 : ℝ) * ∑ θ, x θ ≠ 0 := mul_ne_zero two_ne_zero h
    rw [if_neg h2, if_neg h]
    have : (2 * ∑ θ, x θ)⁻¹ • ((2 : ℝ) • x) = (∑ θ, x θ)⁻¹ • x := by
      rw [smul_smul]; congr 1; field_simp
    rw [this]; ring

/-- Euler identity for subgradients of the homogeneous extension. -/
lemma euler (M : Model Θ) {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) {t : ℝ} {g : Θ → ℝ}
    (hg : M.IsHomSubgrad x t g) : M.Uhom x t = g ⬝ᵥ x := by
  have h0 := hg 0 (fun _ => le_rfl)
  have h2 := hg ((2 : ℝ) • x) (fun θ => by simp; linarith [hx θ])
  rw [Uhom_zero] at h0
  rw [Uhom_two] at h2
  have e0 : g ⬝ᵥ (0 - x) = -(g ⬝ᵥ x) := by simp [dotProduct_neg]
  have e2 : g ⬝ᵥ ((2 : ℝ) • x - x) = g ⬝ᵥ x := by
    congr 1; funext θ; simp; ring
  rw [e0] at h0; rw [e2] at h2
  linarith

lemma subgrad_lower (M : Model Θ) {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) {t : ℝ} {g : Θ → ℝ}
    (hg : M.IsHomSubgrad x t g) {y : Θ → ℝ} (hy : ∀ θ, 0 ≤ y θ) : g ⬝ᵥ y ≤ M.Uhom y t := by
  have h := hg y hy
  rw [euler M hx hg] at h
  have : g ⬝ᵥ x + g ⬝ᵥ (y - x) = g ⬝ᵥ y := by
    rw [dotProduct_sub]; ring
  linarith

/-- The linearized slack. -/
noncomputable def H (M : Model Θ) (γ : ℝ → Θ → ℝ) (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : ℝ :=
  M.contValue f t - ∑ θ, γ t θ * contBelief f t θ

/-- The key identity: `E_f[V] + ∫ H dΛ = E_f[ell]`, plus integrability of `ell` and `H`. -/
lemma key (M : Model Θ) (hM : M.Standing) {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f)
    (Λ : Measure ℝ) [IsFiniteMeasure Λ] (γ : ℝ → Θ → ℝ) (hγ : ∀ θ, Integrable (fun s => γ s θ) Λ) :
    Integrable (fun p : (Θ → ℝ) × ℝ => M.ell Λ γ p.1 p.2) f ∧
    ∫ p, M.V p.1 p.2 ∂f + ∫ t, H M γ f t ∂Λ = ∫ p, M.ell Λ γ p.1 p.2 ∂f := by
  haveI := hf.1
  have hτ : Measurable (fun p : (Θ → ℝ) × ℝ => p.2) := measurable_snd
  have hU := integrable_U M hM hf
  have hV := integrable_V M hM hf
  obtain ⟨hU1, hU2, hU3⟩ := fub Λ f (fun p => p.2) hτ (fun _ => (1 : ℝ)) (integrable_const _)
    (fun p => M.U p.1 p.2) hU
  have hG := fun θ => fub Λ f (fun p => p.2) hτ (fun s => γ s θ) (hγ θ) (fun p => p.1 θ)
    (integrable_coord M hf θ)
  have hcdf : ∀ x : ℝ, ∫ s in Iio x, (1 : ℝ) ∂Λ = cdf Λ x := by
    intro x; rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  have hell : (fun p : (Θ → ℝ) × ℝ => M.ell Λ γ p.1 p.2) = fun p =>
      M.V p.1 p.2 + M.U p.1 p.2 * (∫ s in Iio p.2, (1 : ℝ) ∂Λ) -
        ∑ θ, p.1 θ * ∫ s in Iio p.2, γ s θ ∂Λ := by
    funext p
    simp only [Model.ell, hcdf, dotProduct]
    congr 1
    · ring
    · exact Finset.sum_congr rfl (fun θ _ => mul_comm _ _)
  have hsumI : Integrable (fun p : (Θ → ℝ) × ℝ => ∑ θ, p.1 θ * ∫ s in Iio p.2, γ s θ ∂Λ) f :=
    integrable_finsetSum _ (fun θ _ => (hG θ).2.1)
  have hellI : Integrable (fun p : (Θ → ℝ) × ℝ => M.ell Λ γ p.1 p.2) f := by
    rw [hell]; exact (hV.add hU2).sub hsumI
  refine ⟨hellI, ?_⟩
  have hHdef : (fun t => H M γ f t) = fun t =>
      (1 : ℝ) * (∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, M.U p.1 p.2 ∂f) -
        ∑ θ, γ t θ * ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, p.1 θ ∂f := by
    funext t; simp [H, Model.contValue, contBelief]
  have hsumIΛ : Integrable (fun t => ∑ θ, γ t θ *
      ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, p.1 θ ∂f) Λ :=
    integrable_finsetSum _ (fun θ _ => (hG θ).1)
  rw [hHdef, integral_sub hU1 hsumIΛ, integral_finsetSum _ (fun θ _ => (hG θ).1), hU3,
    hell, integral_sub (show Integrable (fun p : (Θ → ℝ) × ℝ =>
      M.V p.1 p.2 + M.U p.1 p.2 * ∫ s in Iio p.2, (1 : ℝ) ∂Λ) f from hV.add hU2) hsumI,
    integral_add hV hU2,
    integral_finsetSum _ (fun θ _ => (hG θ).2.1)]
  rw [Finset.sum_congr rfl (fun θ _ => (hG θ).2.2)]
  ring

lemma int_dot (M : Model Θ) {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f) (a : Θ → ℝ) :
    Integrable (fun p : (Θ → ℝ) × ℝ => a ⬝ᵥ p.1) f ∧
    ∫ p, a ⬝ᵥ p.1 ∂f = a ⬝ᵥ M.μ0 := by
  have hI : ∀ θ, Integrable (fun p : (Θ → ℝ) × ℝ => a θ * p.1 θ) f :=
    fun θ => (integrable_coord M hf θ).const_mul _
  have e : (fun p : (Θ → ℝ) × ℝ => a ⬝ᵥ p.1) = fun p => ∑ θ, a θ * p.1 θ := by
    funext p; simp [dotProduct]
  rw [e]
  refine ⟨integrable_finsetSum _ (fun θ _ => hI θ), ?_⟩
  rw [integral_finsetSum _ (fun θ _ => hI θ)]
  simp only [dotProduct]
  refine Finset.sum_congr rfl (fun θ _ => ?_)
  rw [integral_const_mul, hf.2.2 θ]

lemma support_ae {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    (f : Measure X) : ∀ᵐ p ∂f, InSupport f p := by
  rw [ae_iff]
  apply measure_null_of_locally_null
  intro x hx
  simp only [InSupport, Set.mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hx
  obtain ⟨s, hs, h0⟩ := hx
  exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, h0⟩

end T1S

open T1S in
theorem solution {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ)
    (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (a : Θ → ℝ)
    (γ : ℝ → Θ → ℝ) (hf : M.InDeltaMu0 f) (hΛ : M.IsMultiplier Λ) (hγ : M.IsSelection f Λ γ)
    (hfoc : M.FOC f Λ γ a) (hocc : M.OCC f) (hcs : M.ComplSlack f Λ) : M.SolvesR f := by
  haveI := hΛ.1
  have hTint : ∀ᵐ t ∂Λ, t ∈ M.Tint := by rw [ae_iff]; exact hΛ.2
  -- value of f
  have hfval : ∫ p, M.V p.1 p.2 ∂f = a ⬝ᵥ M.μ0 := by
    obtain ⟨hellI, hk⟩ := key M hM hf Λ γ hγ.1
    have hH0 : ∫ t, H M γ f t ∂Λ = 0 := by
      have hs : ∫ t, M.slack f t ∂Λ = 0 := by
        have := hcs.2; unfold Model.lagrangian at this; linarith
      rw [← hs]
      apply integral_congr_ae
      filter_upwards [hTint] with t ht
      have hsel := hγ.2 t ht
      simp only [H, Model.slack, euler M (contBelief_nonneg M hf t) hsel, dotProduct]
    have hell : ∫ p, M.ell Λ γ p.1 p.2 ∂f = a ⬝ᵥ M.μ0 := by
      rw [← (int_dot M hf a).2]
      apply integral_congr_ae
      filter_upwards [support_ae f] with p hp
      exact hfoc.2 p hp
    rw [← hell, ← hk, hH0, add_zero]
  refine ⟨⟨hf, hocc⟩, fun f' hf' => ?_⟩
  obtain ⟨hellI, hk⟩ := key M hM hf'.1 Λ γ hγ.1
  have hH : 0 ≤ ∫ t, H M γ f' t ∂Λ := by
    apply integral_nonneg_of_ae
    filter_upwards [hTint] with t ht
    have hsel := hγ.2 t ht
    have hlow := subgrad_lower M (contBelief_nonneg M hf t) hsel
      (contBelief_nonneg M hf'.1 t)
    have hs := hf'.2 t ht
    simp only [Model.slack] at hs
    simp only [H, Pi.zero_apply]
    have : ∑ θ, γ t θ * contBelief f' t θ = γ t ⬝ᵥ contBelief f' t := by simp [dotProduct]
    linarith
  have hbound : ∫ p, M.ell Λ γ p.1 p.2 ∂f' ≤ a ⬝ᵥ M.μ0 := by
    rw [← (int_dot M hf'.1 a).2]
    apply integral_mono_ae hellI (int_dot M hf'.1 a).1
    filter_upwards [ae_D M hf'.1] with p hp
    exact hfoc.1 p hp
  linarith
