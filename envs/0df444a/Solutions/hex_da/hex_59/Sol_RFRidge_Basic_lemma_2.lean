-- Prove2me | solution 1 for RFRidge.Basic.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:16.329813+00:00
-- url     : https://prove2.me/submissions/0a4e0818-c32c-40ec-867c-f3c09a538beb

import Mathlib
import Definitions.hex_7c.hex_33.Def_RFRidge_Basic_Model

open MeasureTheory Matrix
open scoped Matrix

namespace RFRidge.Basic

set_option synthInstance.maxHeartbeats 80000 in
theorem lemma_2_proved {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
    (π : Measure W) [IsProbabilityMeasure π] (ψ : X → W → ℝ) (κ : ℝ) (hA : RFAssumptions ψ κ)
    (ρ : Measure (X × ℝ)) [IsProbabilityMeasure ρ] (hy : Integrable (fun p : X × ℝ => p.2) ρ)
    (L : Lp ℝ 2 ρ.fst →L[ℝ] Lp ℝ 2 ρ.fst)
    (hL : ∀ g : Lp ℝ 2 ρ.fst,
      (L g : X → ℝ) =ᵐ[ρ.fst] fun x => ∫ z, kernelOf π ψ x z * g z ∂ρ.fst)
    (fρ : X → ℝ) (hfρ2 : MemLp fρ 2 ρ.fst)
    (hfρ : ∀ s : Set X, MeasurableSet s → ∫ p in s ×ˢ Set.univ, p.2 ∂ρ = ∫ x in s, fρ x ∂ρ.fst)
    (M : ℕ) :
    let v : Lp ℝ 2 ρ.fst := (LinearMap.range L.toLinearMap)ᗮ.starProjection (hfρ2.toLp fρ)
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin M => π),
      (∀ (n : ℕ) (z : Fin n → X × ℝ) (lam : ℝ), 0 < lam →
        ∫ x, (featureMap ψ ω x ⬝ᵥ
          ((empCov ψ ω z + lam • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ
            featureAdjoint ψ ρ.fst ω v)) ^ 2 ∂ρ.fst = 0) ∧
      (∀ (n : ℕ) (z : Fin n → X × ℝ) (lam : ℝ), 0 < lam →
        ∫ x, rfEstimator ψ lam z ω x * v x ∂ρ.fst = 0) ∧
      (∀ β : Fin M → ℝ, ∫ x, (featureMap ψ ω x ⬝ᵥ β) * v x ∂ρ.fst = 0) := by
  intro v
  set K : Submodule ℝ (Lp ℝ 2 ρ.fst) := LinearMap.range L.toLinearMap with hKdef
  -- v is the orthogonal projection onto Kᗮ; membership:
  have hv_orth : v ∈ Kᗮ := Submodule.starProjection_apply_mem _ _
  -- v as a function is MemLp 2 (ρ.fst is a probability measure)
  have hvLp : MemLp (fun x => (v : X → ℝ) x) 2 ρ.fst := Lp.memLp v
  have hvsm : AEStronglyMeasurable (fun x => (v : X → ℝ) x) ρ.fst := hvLp.aestronglyMeasurable
  -- ψ section facts
  have hψmeas : Measurable (Function.uncurry ψ) := hA.measurable
  have hκ0 : (0 : ℝ) ≤ κ := le_trans zero_le_one hA.one_le_kappa
  have hψω : ∀ w, Measurable (ψ · w) := fun w =>
    hψmeas.comp (measurable_id.prodMk measurable_const)
  have hψx : ∀ x, Measurable (ψ x) := fun x =>
    hψmeas.comp (measurable_const.prodMk measurable_id)
  have hψwMemLp : ∀ w, MemLp (ψ · w) 2 ρ.fst := fun w =>
    MemLp.of_bound (hψω w).aestronglyMeasurable κ (by
      filter_upwards with x; simp only [Real.norm_eq_abs]; exact hA.bound x w)
  have hψwInt : ∀ w, Integrable (ψ · w) ρ.fst := fun w =>
    (hψwMemLp w).integrable (by norm_num)
  -- Orthogonality: for every g ∈ L², ⟪L g, v⟫ = 0, i.e. ∫ (L g) x * v x = 0.
  have horth : ∀ g : Lp ℝ 2 ρ.fst, ∫ x, (L g : X → ℝ) x * (v : X → ℝ) x ∂ρ.fst = 0 := by
    intro g
    have hmem : L g ∈ K := ⟨g, rfl⟩
    have hinner : inner ℝ (L g) v = 0 := (Submodule.mem_orthogonal K v).mp hv_orth (L g) hmem
    rw [L2.inner_def] at hinner
    -- inner on ℝ: inner ℝ a b = b * a (conj trivial); convert
    have h2 : (∫ x, (L g : X → ℝ) x * (v : X → ℝ) x ∂ρ.fst)
        = ∫ x, @inner ℝ ℝ _ ((v : X → ℝ) x) ((L g : X → ℝ) x) ∂ρ.fst := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [Pi.mul_apply, RCLike.inner_apply, RCLike.conj_to_real]
    have h3 : (∫ x, @inner ℝ ℝ _ ((L g : X → ℝ) x) ((v : X → ℝ) x) ∂ρ.fst)
        = ∫ x, @inner ℝ ℝ _ ((v : X → ℝ) x) ((L g : X → ℝ) x) ∂ρ.fst := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [Pi.mul_apply, RCLike.inner_apply, RCLike.conj_to_real]
      exact mul_comm _ _
    rw [h2, ← h3]
    exact hinner
  -- g := v itself in orthogonality, expanded by Fubini (lemma_1 pattern):
  -- 0 = ∫x (L v) x * v x = ∫ω C(ω)^2 dπ where C(ω) = ∫x ψ x ω * v x.
  -- Hence C = 0 π-a.e.; clauses for ω drawn from π^⊗M follow coordinatewise.
  -- Fubini expansion (general f,g ∈ L²(ρ.fst) version, proved inline):
  have hfub : ∀ (f g : X → ℝ), MemLp f 2 ρ.fst → MemLp g 2 ρ.fst →
      (∫ x, (∫ z, kernelOf π ψ x z * g z ∂ρ.fst) * f x ∂ρ.fst)
        = ∫ ω, (∫ x, f x * ψ x ω ∂ρ.fst) * (∫ z, g z * ψ z ω ∂ρ.fst) ∂π := by
    intro f g hf hg
    have hfint : Integrable f ρ.fst := hf.integrable (by norm_num)
    have hgint : Integrable g ρ.fst := hg.integrable (by norm_num)
    have stepA : ∀ x, (∫ z, kernelOf π ψ x z * g z ∂ρ.fst)
        = ∫ ω, ψ x ω * (∫ z, ψ z ω * g z ∂ρ.fst) ∂π := by
      intro x
      have hbound_sm : AEStronglyMeasurable (fun p : W × X => ψ x p.1 * ψ p.2 p.1) (π.prod ρ.fst) := by
        have hm1 : Measurable (fun p : W × X => ψ x p.1) := (hψx x).comp measurable_fst
        have hm2 : Measurable (fun p : W × X => ψ p.2 p.1) := hψmeas.comp measurable_swap
        exact (hm1.mul hm2).aestronglyMeasurable
      have hg_snd : Integrable (fun p : W × X => g p.2) (π.prod ρ.fst) := hgint.comp_snd π
      have hInt : Integrable (Function.uncurry (fun ω z => ψ x ω * ψ z ω * g z)) (π.prod ρ.fst) := by
        have h := hg_snd.bdd_mul hbound_sm (c := κ * κ) (by
          filter_upwards with p
          simp only [Real.norm_eq_abs]
          rw [abs_mul]
          exact mul_le_mul (hA.bound x p.1) (hA.bound p.2 p.1) (abs_nonneg _) hκ0)
        exact h
      have hswap := integral_integral_swap hInt (μ := π) (ν := ρ.fst)
      have hLHS : (∫ z, kernelOf π ψ x z * g z ∂ρ.fst)
          = ∫ z, ∫ ω, ψ x ω * ψ z ω * g z ∂π ∂ρ.fst := by
        apply integral_congr_ae
        filter_upwards with z
        rw [kernelOf, integral_mul_const]
      rw [hLHS, ← hswap]
      apply integral_congr_ae
      filter_upwards with ω
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring
    set H : W → ℝ := fun ω => ∫ z, ψ z ω * g z ∂ρ.fst with hHdef
    have hHbound : ∀ ω, |H ω| ≤ κ * ∫ z, |g z| ∂ρ.fst := by
      intro ω
      have hintω : Integrable (fun z => ψ z ω * g z) ρ.fst :=
        hgint.bdd_mul (hψω ω).aestronglyMeasurable
          (by filter_upwards with z; simp only [Real.norm_eq_abs]; exact hA.bound z ω)
      calc |H ω| = ‖H ω‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z, ‖ψ z ω * g z‖ ∂ρ.fst := norm_integral_le_integral_norm _
        _ = ∫ z, |ψ z ω * g z| ∂ρ.fst := by simp [Real.norm_eq_abs]
        _ ≤ ∫ z, κ * |g z| ∂ρ.fst := by
            apply integral_mono_ae (hintω.norm) ((hgint.norm).const_mul κ)
            filter_upwards with z
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hA.bound z ω) (abs_nonneg _)
        _ = κ * ∫ z, |g z| ∂ρ.fst := integral_const_mul _ _
    have hHint : Integrable H π := by
      apply Integrable.mono' (integrable_const (κ * ∫ z, |g z| ∂ρ.fst))
      · have hInt2 : Integrable (fun p : X × W => ψ p.1 p.2 * g p.1) (ρ.fst.prod π) := by
          have hg_fst : Integrable (fun p : X × W => g p.1) (ρ.fst.prod π) := hgint.comp_fst π
          have hsm : AEStronglyMeasurable (fun p : X × W => ψ p.1 p.2) (ρ.fst.prod π) :=
            hψmeas.aestronglyMeasurable
          exact hg_fst.bdd_mul hsm (by
            filter_upwards with p; simp only [Real.norm_eq_abs]; exact hA.bound p.1 p.2)
        have := hInt2.integral_prod_right (μ := ρ.fst) (ν := π)
        exact this.aestronglyMeasurable
      · filter_upwards with ω
        simp only [Real.norm_eq_abs]
        exact hHbound ω
    have hInt3 : Integrable (Function.uncurry (fun x ω => f x * ψ x ω * H ω)) (ρ.fst.prod π) := by
      have hf_fst : Integrable (fun p : X × W => f p.1) (ρ.fst.prod π) := hfint.comp_fst π
      have hsmψ : AEStronglyMeasurable (fun p : X × W => ψ p.1 p.2) (ρ.fst.prod π) :=
        hψmeas.aestronglyMeasurable
      have h1 : Integrable (fun p : X × W => f p.1 * ψ p.1 p.2) (ρ.fst.prod π) :=
        hf_fst.mul_bdd hsmψ (by filter_upwards with p; simp only [Real.norm_eq_abs]; exact hA.bound p.1 p.2)
      have hsmH : AEStronglyMeasurable (fun p : X × W => H p.2) (ρ.fst.prod π) :=
        hHint.aestronglyMeasurable.comp_snd
      have h2 : Integrable (fun p : X × W => (f p.1 * ψ p.1 p.2) * H p.2) (ρ.fst.prod π) :=
        h1.mul_bdd hsmH (by
          filter_upwards with p
          simp only [Real.norm_eq_abs]
          exact hHbound p.2)
      exact h2
    have hswap2 := integral_integral_swap hInt3 (μ := ρ.fst) (ν := π)
    have hLHS2 : (∫ x, (∫ z, kernelOf π ψ x z * g z ∂ρ.fst) * f x ∂ρ.fst)
        = ∫ x, ∫ ω, f x * ψ x ω * H ω ∂π ∂ρ.fst := by
      apply integral_congr_ae
      filter_upwards with x
      rw [stepA x, mul_comm (∫ ω, ψ x ω * ∫ z, ψ z ω * g z ∂ρ.fst ∂π) (f x),
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ω
      simp only [hHdef]
      ring
    rw [hLHS2, hswap2]
    apply integral_congr_ae
    filter_upwards with ω
    have hHeq : H ω = ∫ z, g z * ψ z ω ∂ρ.fst := by
      rw [hHdef]
      apply integral_congr_ae
      filter_upwards with z
      ring
    rw [hHeq, integral_mul_const]
  -- C(ω) := ∫ x, (v x) * ψ x ω; from g := v: ∫ C² ∂π = 0.
  have hC2 : (∫ ω, (∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) ^ 2 ∂π) = 0 := by
    have h0 := horth v
    have step1 : (∫ x, (L v : X → ℝ) x * (v : X → ℝ) x ∂ρ.fst)
        = ∫ x, (∫ z, kernelOf π ψ x z * (v : X → ℝ) z ∂ρ.fst) * (v : X → ℝ) x ∂ρ.fst := by
      apply integral_congr_ae
      filter_upwards [hL v] with x hx
      rw [hx]
    rw [step1] at h0
    rw [hfub (fun x => (v : X → ℝ) x) (fun x => (v : X → ℝ) x) hvLp hvLp] at h0
    -- h0 : ∫ ω, C ω * C ω = 0; convert to C^2
    rw [← h0]
    apply integral_congr_ae
    filter_upwards with ω
    ring
  -- C² integrable and a.e. zero ⇒ C = 0 π-a.e.
  have hCint : Integrable (fun ω => (∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) ^ 2) π := by
    -- C is bounded: |C ω| ≤ κ ∫|v|; C measurable via integral_prod_right as before
    have hvint : Integrable (fun x => (v : X → ℝ) x) ρ.fst := hvLp.integrable (by norm_num)
    have hCb : ∀ ω, |∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst| ≤ κ * ∫ x, |(v : X → ℝ) x| ∂ρ.fst := by
      intro ω
      have hintω : Integrable (fun x => (v : X → ℝ) x * ψ x ω) ρ.fst :=
        hvint.mul_bdd (hψω ω).aestronglyMeasurable
          (by filter_upwards with x; simp only [Real.norm_eq_abs]; exact hA.bound x ω)
      calc |∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst| = ‖∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖(v : X → ℝ) x * ψ x ω‖ ∂ρ.fst := norm_integral_le_integral_norm _
        _ = ∫ x, |(v : X → ℝ) x * ψ x ω| ∂ρ.fst := by simp [Real.norm_eq_abs]
        _ ≤ ∫ x, |(v : X → ℝ) x| * κ ∂ρ.fst := by
            apply integral_mono_ae (hintω.norm) ((hvint.norm).mul_const κ)
            filter_upwards with x
            simp only [Real.norm_eq_abs, abs_mul]
            have := hA.bound x ω
            nlinarith [abs_nonneg ((v : X → ℝ) x), abs_nonneg (ψ x ω)]
        _ = (∫ x, |(v : X → ℝ) x| ∂ρ.fst) * κ := integral_mul_const _ _
        _ = κ * ∫ x, |(v : X → ℝ) x| ∂ρ.fst := by ring
    have hCsm : AEStronglyMeasurable (fun ω => ∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) π := by
      have hInt2 : Integrable (fun p : X × W => (v : X → ℝ) p.1 * ψ p.1 p.2) (ρ.fst.prod π) := by
        have hf_fst : Integrable (fun p : X × W => (v : X → ℝ) p.1) (ρ.fst.prod π) := hvint.comp_fst π
        have hsmψ : AEStronglyMeasurable (fun p : X × W => ψ p.1 p.2) (ρ.fst.prod π) :=
          hψmeas.aestronglyMeasurable
        exact hf_fst.mul_bdd hsmψ (by filter_upwards with p; simp only [Real.norm_eq_abs]; exact hA.bound p.1 p.2)
      have := hInt2.integral_prod_right (μ := ρ.fst) (ν := π)
      exact this.aestronglyMeasurable
    apply Integrable.mono' (integrable_const ((κ * ∫ x, |(v : X → ℝ) x| ∂ρ.fst) ^ 2))
    · have hmul := hCsm.mul hCsm
      refine hmul.congr ?_
      filter_upwards with ω
      show (∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) * (∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst)
        = (∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) ^ 2
      rw [sq]
    · filter_upwards with ω
      simp only [Real.norm_eq_abs]
      have h1 := hCb ω
      have h2 : |(∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) ^ 2|
          = |∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst| * |∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst| := by
        rw [sq, abs_mul]
      rw [h2, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hC0 : ∀ᵐ ω ∂π, (∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) = 0 := by
    have hnn2 : (fun _ : W => (0:ℝ)) ≤ᵐ[π] (fun ω => (∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) ^ 2) := by
      filter_upwards with ω
      exact sq_nonneg _
    have := (integral_eq_zero_iff_of_nonneg_ae hnn2 hCint).mp hC2
    filter_upwards [this] with ω hω
    have : (∫ x, (v : X → ℝ) x * ψ x ω ∂ρ.fst) ^ 2 = 0 := by simpa using hω
    exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp this
  -- Lift to π^⊗M: for a.e. ω, every coordinate satisfies C(ω j) = 0.
  have hcoord : ∀ᵐ ω ∂(Measure.pi fun _ : Fin M => π),
      ∀ j : Fin M, (∫ x, (v : X → ℝ) x * ψ x (ω j) ∂ρ.fst) = 0 := by
    have hev : ∀ j : Fin M, ∀ᵐ ω ∂(Measure.pi fun _ : Fin M => π),
        (∫ x, (v : X → ℝ) x * ψ x (ω j) ∂ρ.fst) = 0 := by
      intro j
      have ht := (MeasureTheory.Measure.tendsto_eval_ae_ae (μ := fun _ : Fin M => π) (i := j)).eventually hC0
      exact ht
    exact Filter.eventually_all.mpr hev
  filter_upwards [hcoord] with ω hω
  have hswap0 : ∀ j, ∫ x, ψ x (ω j) * (v : X → ℝ) x ∂ρ.fst = 0 := by
    intro j
    calc (∫ x, ψ x (ω j) * (v : X → ℝ) x ∂ρ.fst)
        = ∫ x, (v : X → ℝ) x * ψ x (ω j) ∂ρ.fst := by
          apply integral_congr_ae
          filter_upwards with x
          ring
      _ = 0 := hω j
  have hvint : Integrable (fun x => (v : X → ℝ) x) ρ.fst := hvLp.integrable (by norm_num)
  have hψvint : ∀ j, Integrable (fun x => ψ x (ω j) * (v : X → ℝ) x) ρ.fst := fun j =>
    hvint.bdd_mul (hψω (ω j)).aestronglyMeasurable (by
      filter_upwards with x
      simp only [Real.norm_eq_abs]
      exact hA.bound x (ω j))
  have hcl3 : ∀ β : Fin M → ℝ, ∫ x, (featureMap ψ ω x ⬝ᵥ β) * (v : X → ℝ) x ∂ρ.fst = 0 := by
    intro β
    have hpt : ∀ x, (featureMap ψ ω x ⬝ᵥ β) * (v : X → ℝ) x
        = ∑ j, (β j * (Real.sqrt M)⁻¹) * (ψ x (ω j) * (v : X → ℝ) x) := by
      intro x
      have hdot : featureMap ψ ω x ⬝ᵥ β = ∑ j, ((Real.sqrt M)⁻¹ * ψ x (ω j)) * β j := rfl
      rw [hdot, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [integral_congr_ae (μ := ρ.fst) (Filter.Eventually.of_forall hpt), integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro j _
      rw [integral_const_mul, hswap0 j, mul_zero]
    · intro j _
      exact (hψvint j).const_mul _
  refine ⟨?_, ?_, ?_⟩
  · intro n z lam _hlam
    have hfeat : featureAdjoint ψ ρ.fst ω v = 0 := by
      funext j
      simp only [featureAdjoint, Pi.zero_apply]
      rw [hswap0 j, mul_zero]
    rw [hfeat, mulVec_zero]
    have hz : ∀ x, (featureMap ψ ω x ⬝ᵥ (0 : Fin M → ℝ)) ^ 2 = 0 := by
      intro x
      simp [dotProduct]
    rw [integral_congr_ae (μ := ρ.fst) (Filter.Eventually.of_forall hz)]
    simp
  · intro n z lam _hlam
    exact hcl3 (rfWeights ψ lam z ω)
  · intro β
    exact hcl3 β

end RFRidge.Basic

theorem solution {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
    (π : Measure W) [IsProbabilityMeasure π] (ψ : X → W → ℝ) (κ : ℝ)
    (hA : RFRidge.Basic.RFAssumptions ψ κ)
    (ρ : Measure (X × ℝ)) [IsProbabilityMeasure ρ]
    (hy : Integrable (fun p : X × ℝ => p.2) ρ)
    (L : Lp ℝ 2 ρ.fst →L[ℝ] Lp ℝ 2 ρ.fst)
    (hL : ∀ g : Lp ℝ 2 ρ.fst,
      (L g : X → ℝ) =ᵐ[ρ.fst] fun x => ∫ z, RFRidge.Basic.kernelOf π ψ x z * g z ∂ρ.fst)
    (fρ : X → ℝ) (hfρ2 : MemLp fρ 2 ρ.fst)
    (hfρ : ∀ s : Set X, MeasurableSet s → ∫ p in s ×ˢ Set.univ, p.2 ∂ρ = ∫ x in s, fρ x ∂ρ.fst)
    (M : ℕ) :
    let v : Lp ℝ 2 ρ.fst := (LinearMap.range L.toLinearMap)ᗮ.starProjection (hfρ2.toLp fρ)
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin M => π),
      (∀ (n : ℕ) (z : Fin n → X × ℝ) (lam : ℝ), 0 < lam →
        ∫ x, (RFRidge.Basic.featureMap ψ ω x ⬝ᵥ
          ((RFRidge.Basic.empCov ψ ω z + lam • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ
            RFRidge.Basic.featureAdjoint ψ ρ.fst ω v)) ^ 2 ∂ρ.fst = 0) ∧
      (∀ (n : ℕ) (z : Fin n → X × ℝ) (lam : ℝ), 0 < lam →
        ∫ x, RFRidge.Basic.rfEstimator ψ lam z ω x * v x ∂ρ.fst = 0) ∧
      (∀ β : Fin M → ℝ, ∫ x, (RFRidge.Basic.featureMap ψ ω x ⬝ᵥ β) * v x ∂ρ.fst = 0) :=
  RFRidge.Basic.lemma_2_proved π ψ κ hA ρ hy L hL fρ hfρ2 hfρ M
