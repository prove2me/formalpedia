-- Prove2me | solution 1 for RFRidge.Basic.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:13:36.971891+00:00
-- url     : https://prove2.me/submissions/05087746-d25b-4116-b1fd-138eee5909d7

import Mathlib
import Definitions.hex_7c.hex_33.Def_RFRidge_Basic_Model

open MeasureTheory

namespace RFRidge.Basic

variable {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
  (π : Measure W) [IsProbabilityMeasure π] (ψ : X → W → ℝ) (κ : ℝ) (hA : RFAssumptions ψ κ)
  (ρX : Measure X) [IsProbabilityMeasure ρX]
  (f g : X → ℝ) (hf : MemLp f 2 ρX) (hg : MemLp g 2 ρX)

include π ψ κ hA ρX f g hf hg in
theorem lemma_1_proved :
    ∫ x, f x * (∫ z, kernelOf π ψ x z * g z ∂ρX) ∂ρX
      = ∫ ω, (∫ x, f x * ψ x ω ∂ρX) * (∫ z, g z * ψ z ω ∂ρX) ∂π := by
  have hψ : Measurable (Function.uncurry ψ) := hA.measurable
  have hκ0 : (0 : ℝ) ≤ κ := le_trans zero_le_one hA.one_le_kappa
  have hψx : ∀ x, Measurable (ψ x) := fun x => hψ.comp (measurable_const.prodMk measurable_id)
  have hψω : ∀ ω, Measurable (ψ · ω) := fun ω => hψ.comp (measurable_id.prodMk measurable_const)
  have hfint : Integrable f ρX := hf.integrable (by norm_num)
  have hgint : Integrable g ρX := hg.integrable (by norm_num)
  have hfsm : AEStronglyMeasurable f ρX := hf.aestronglyMeasurable
  have hgsm : AEStronglyMeasurable g ρX := hg.aestronglyMeasurable
  -- ψ · ω bounded integrable sections
  have hψω_int : ∀ ω, Integrable (ψ · ω) ρX := by
    intro ω
    apply Integrable.mono' (integrable_const κ) (hψω ω).aestronglyMeasurable
    filter_upwards with x
    simp only [Real.norm_eq_abs]
    exact hA.bound x ω
  have hψx_int : ∀ x, Integrable (ψ x) π := by
    intro x
    apply Integrable.mono' (integrable_const κ) (hψx x).aestronglyMeasurable
    filter_upwards with ω
    simp only [Real.norm_eq_abs]
    exact hA.bound x ω
  -- A: for each ω, z ↦ ψ z ω * g z integrable
  have hAint : ∀ ω, Integrable (fun z => ψ z ω * g z) ρX := by
    intro ω
    exact hgint.bdd_mul (hψω ω).aestronglyMeasurable
      (by filter_upwards with z; simp only [Real.norm_eq_abs]; exact hA.bound z ω)
  have hfg_int : ∀ ω, Integrable (fun x => f x * ψ x ω) ρX := by
    intro ω
    exact hfint.mul_bdd (hψω ω).aestronglyMeasurable
      (by filter_upwards with x; simp only [Real.norm_eq_abs]; exact hA.bound x ω)
  -- B: triple integrand over ρX.prod π: (x,ω) ↦ f x * ψ x ω * ψ z ω not yet; do stepwise.
  -- Step 1 (inner swap): ∀x, ∫z kernelOf * g = ∫ω ψ x ω * (∫z ψ z ω * g z)
  have step1 : ∀ x, (∫ z, kernelOf π ψ x z * g z ∂ρX)
      = ∫ ω, ψ x ω * (∫ z, ψ z ω * g z ∂ρX) ∂π := by
    intro x
    have hInt : Integrable (Function.uncurry (fun ω z => ψ x ω * ψ z ω * g z)) (π.prod ρX) := by
      -- rewrite as (fun p => ψ x p.1 * ψ p.2 p.1) * g p.2, bounded factor times g∘snd
      have hbound_sm : AEStronglyMeasurable (fun p : W × X => ψ x p.1 * ψ p.2 p.1) (π.prod ρX) := by
        have hm1 : Measurable (fun p : W × X => ψ x p.1) := (hψx x).comp measurable_fst
        have hm2 : Measurable (fun p : W × X => ψ p.2 p.1) := hψ.comp measurable_swap
        exact (hm1.mul hm2).aestronglyMeasurable
      have hg_snd : Integrable (fun p : W × X => g p.2) (π.prod ρX) := hgint.comp_snd π
      have h := hg_snd.bdd_mul hbound_sm (c := κ * κ) (by
        filter_upwards with p
        simp only [Real.norm_eq_abs]
        rw [abs_mul]
        exact mul_le_mul (hA.bound x p.1) (hA.bound p.2 p.1) (abs_nonneg _) hκ0)
      exact h
    have hswap := integral_integral_swap hInt (μ := π) (ν := ρX)
    -- hswap : ∫ ω, ∫ z, ψ x ω * ψ z ω * g z = ∫ z, ∫ ω, ...
    have hLHS : (∫ z, kernelOf π ψ x z * g z ∂ρX) = ∫ z, ∫ ω, ψ x ω * ψ z ω * g z ∂π ∂ρX := by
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
  -- Step 2: LHS = ∫x f x * ∫ω ψ x ω * H ω where H ω = ∫z ψ z ω * g z
  --   = ∫ω (∫x f x * ψ x ω) * H ω  via swap over ρX.prod π of (x,ω) ↦ f x * ψ x ω * H ω
  -- First integrability of H and bound
  set H : W → ℝ := fun ω => ∫ z, ψ z ω * g z ∂ρX with hHdef
  have hHbound : ∀ ω, |H ω| ≤ κ * ∫ z, |g z| ∂ρX := by
    intro ω
    calc |H ω| = ‖H ω‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖ψ z ω * g z‖ ∂ρX := norm_integral_le_integral_norm _
      _ = ∫ z, |ψ z ω * g z| ∂ρX := by simp [Real.norm_eq_abs]
      _ ≤ ∫ z, κ * |g z| ∂ρX := by
          apply integral_mono_ae (hAint ω |>.norm) ((hgint.norm).const_mul κ)
          filter_upwards with z
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hA.bound z ω) (abs_nonneg _)
      _ = κ * ∫ z, |g z| ∂ρX := integral_const_mul _ _
  have hHint : Integrable H π := by
    apply Integrable.mono' (integrable_const (κ * ∫ z, |g z| ∂ρX))
    · -- AEStronglyMeasurable H: H = fun ω => ∫ z, ψ z ω * g z; use integral_prod_right machinery
      have hInt2 : Integrable (fun p : X × W => ψ p.1 p.2 * g p.1) (ρX.prod π) := by
        have hg_fst : Integrable (fun p : X × W => g p.1) (ρX.prod π) := hgint.comp_fst π
        have hsm : AEStronglyMeasurable (fun p : X × W => ψ p.1 p.2) (ρX.prod π) :=
          hψ.aestronglyMeasurable
        exact hg_fst.bdd_mul hsm (by
          filter_upwards with p; simp only [Real.norm_eq_abs]; exact hA.bound p.1 p.2)
      have := hInt2.integral_prod_right (μ := ρX) (ν := π)
      -- this : Integrable (fun ω => ∫ x, ψ x ω * g x ∂ρX) π  (up to defeq)
      exact this.aestronglyMeasurable
    · filter_upwards with ω
      simp only [Real.norm_eq_abs]
      exact hHbound ω
  -- triple for step2
  have hInt3 : Integrable (Function.uncurry (fun x ω => f x * ψ x ω * H ω)) (ρX.prod π) := by
    -- (fun p => f p.1 * ψ p.1 p.2) integrable over prod? f∘fst * ψ bounded: use bdd_mul with f∘fst integrable
    have hf_fst : Integrable (fun p : X × W => f p.1) (ρX.prod π) := hfint.comp_fst π
    have hsmψ : AEStronglyMeasurable (fun p : X × W => ψ p.1 p.2) (ρX.prod π) := hψ.aestronglyMeasurable
    have h1 : Integrable (fun p : X × W => f p.1 * ψ p.1 p.2) (ρX.prod π) :=
      hf_fst.mul_bdd hsmψ (by filter_upwards with p; simp only [Real.norm_eq_abs]; exact hA.bound p.1 p.2)
    -- multiply by H∘snd, H bounded? H not bounded a priori by const? hHbound gives const bound C0
    set C0 : ℝ := κ * ∫ z, |g z| ∂ρX with hC0
    have hsmH : AEStronglyMeasurable (fun p : X × W => H p.2) (ρX.prod π) :=
      hHint.aestronglyMeasurable.comp_snd
    have h2 : Integrable (fun p : X × W => (f p.1 * ψ p.1 p.2) * H p.2) (ρX.prod π) :=
      h1.mul_bdd hsmH (by
        filter_upwards with p
        simp only [Real.norm_eq_abs]
        exact hHbound p.2)
    exact h2
  have hswap2 := integral_integral_swap hInt3 (μ := ρX) (ν := π)
  -- LHS rewriting
  have hLHS2 : (∫ x, f x * (∫ z, kernelOf π ψ x z * g z ∂ρX) ∂ρX)
      = ∫ x, ∫ ω, f x * ψ x ω * H ω ∂π ∂ρX := by
    apply integral_congr_ae
    filter_upwards with x
    rw [step1 x, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ω
    ring
  rw [hLHS2, hswap2]
  apply integral_congr_ae
  filter_upwards with ω
  have hHeq : H ω = ∫ z, g z * ψ z ω ∂ρX := by
    rw [hHdef]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [hHeq, ← integral_mul_const]

end RFRidge.Basic

theorem solution {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
    (π : Measure W) [IsProbabilityMeasure π] (ψ : X → W → ℝ) (κ : ℝ)
    (hA : RFRidge.Basic.RFAssumptions ψ κ)
    (ρX : Measure X) [IsProbabilityMeasure ρX]
    (f g : X → ℝ) (hf : MemLp f 2 ρX) (hg : MemLp g 2 ρX) :
    ∫ x, f x * (∫ z, RFRidge.Basic.kernelOf π ψ x z * g z ∂ρX) ∂ρX
      = ∫ ω, (∫ x, f x * ψ x ω ∂ρX) * (∫ z, g z * ψ z ω ∂ρX) ∂π :=
  RFRidge.Basic.lemma_1_proved π ψ κ hA ρX f g hf hg
