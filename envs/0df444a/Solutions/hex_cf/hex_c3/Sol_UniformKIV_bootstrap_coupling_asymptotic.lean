-- Prove2me | solution 1 for UniformKIV.bootstrap_coupling_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:45:22.715323+00:00
-- url     : https://prove2.me/submissions/99b10de7-920c-421f-a06f-90a1f9a8af38

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates
import Theorems.hex_f0.hex_0a.Thm_UniformKIV_feasible_bootstrap_asymptotic
import Theorems.hex_89.hex_28.Thm_UniformKIV_bootstrap_gaussian_coupling_asymptotic

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4) :
    ∃ (a K : ℝ), 0 < a ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ν : Measure Hx, IsGaussianWithCov ν (SigmaU M (μ n) (lam n)) →
      ∃ κ : Kernel (Fin n → 𝒵 × 𝒳 × ℝ) ((Fin n → Fin n → ℝ) × Hx),
        IsMarkovKernel κ ∧ (∀ D, (κ D).map Prod.fst = multLaw n) ∧
        (∀ D, (κ D).map Prod.snd = ν) ∧
        (sampleLaw M n {D | 1 / (n : ℝ) < (κ D {p | K * (n : ℝ) ^ (-a) * Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖p.2 - bootB M n D (μ n) (lam n) p.1‖}).toReal}).toReal ≤ 1 / (n : ℝ) := by
  obtain ⟨a1, K1, ha1, hK1, h1⟩ := UniformKIV.feasible_bootstrap_asymptotic M κx κz σbar σlow hM hNF
    α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1
    hbias hTable2 hTable3
  obtain ⟨a2, K2, ha2, hK2, h2⟩ := UniformKIV.bootstrap_gaussian_coupling_asymptotic M κx κz σbar
    σlow hM hNF α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime
    hA3 hD1 hbias hTable2 hTable3
  refine ⟨min a1 a2, K1 + K2, lt_min ha1 ha2, by linarith, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn
  intro ν hν
  obtain ⟨κ, hκ, hfst, hsnd, hbad⟩ := hn2 ν hν
  refine ⟨κ, hκ, hfst, hsnd, ?_⟩
  haveI : IsProbabilityMeasure M.P := hM.1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set m := Real.sqrt (mtilde M (μ n) (lam n)) with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  set Bt : (Fin n → 𝒵 × 𝒳 × ℝ) → (Fin n → Fin n → ℝ) → Hx := fun D hm =>
    bootB M n D (μ n) (lam n) hm with hBt
  set Zt : (Fin n → 𝒵 × 𝒳 × ℝ) → (Fin n → Fin n → ℝ) → Hx := fun D hm =>
    ZB M n D (μ n) (lam n) hm with hZt
  set A : Set (Fin n → 𝒵 × 𝒳 × ℝ) := {D | 1 / (2 * (n : ℝ)) < (multLaw n {hm | K1 *
    (n : ℝ) ^ (-a1) * m < ‖Bt D hm - Zt D hm‖}).toReal} with hA
  set B : Set (Fin n → 𝒵 × 𝒳 × ℝ) := {D | 1 / (2 * (n : ℝ)) < (κ D {p | K2 *
    (n : ℝ) ^ (-a2) * m < ‖p.2 - Zt D p.1‖}).toReal} with hB
  have e1 : (n : ℝ) ^ (-a1) ≤ (n : ℝ) ^ (-min a1 a2) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by simp [min_le_left])
  have e2 : (n : ℝ) ^ (-a2) ≤ (n : ℝ) ^ (-min a1 a2) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by simp [min_le_right])
  have f1 : K1 * (n : ℝ) ^ (-a1) * m ≤ K1 * (n : ℝ) ^ (-min a1 a2) * m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hK1.le) hm0
  have f2 : K2 * (n : ℝ) ^ (-a2) * m ≤ K2 * (n : ℝ) ^ (-min a1 a2) * m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hK2.le) hm0
  have hhalf : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by field_simp; ring
  have hsubD : {D | 1 / (n : ℝ) < (κ D {p | (K1 + K2) * (n : ℝ) ^ (-min a1 a2) * m <
      ‖p.2 - Bt D p.1‖}).toReal} ⊆ A ∪ B := by
    intro D hD
    by_contra hc
    simp only [Set.mem_union, hA, hB, Set.mem_setOf_eq, not_or, not_lt] at hc
    simp only [Set.mem_setOf_eq] at hD
    haveI : IsProbabilityMeasure (κ D) := hκ.isProbabilityMeasure D
    have hsub : {p : (Fin n → Fin n → ℝ) × Hx | (K1 + K2) * (n : ℝ) ^ (-min a1 a2) * m <
        ‖p.2 - Bt D p.1‖} ⊆ {p | K2 * (n : ℝ) ^ (-a2) * m < ‖p.2 - Zt D p.1‖} ∪
        Prod.fst ⁻¹' {hm | K1 * (n : ℝ) ^ (-a1) * m < ‖Bt D hm - Zt D hm‖} := by
      intro p hp
      by_contra hc'
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_setOf_eq, not_or, not_lt] at hc'
      simp only [Set.mem_setOf_eq] at hp
      have htri : ‖p.2 - Bt D p.1‖ ≤ ‖p.2 - Zt D p.1‖ + ‖Bt D p.1 - Zt D p.1‖ := by
        calc ‖p.2 - Bt D p.1‖ = ‖(p.2 - Zt D p.1) - (Bt D p.1 - Zt D p.1)‖ := by
              congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      nlinarith [hc'.1, hc'.2]
    have hle : κ D (Prod.fst ⁻¹' {hm | K1 * (n : ℝ) ^ (-a1) * m < ‖Bt D hm - Zt D hm‖}) ≤
        multLaw n {hm | K1 * (n : ℝ) ^ (-a1) * m < ‖Bt D hm - Zt D hm‖} := by
      rw [← hfst D]; exact Measure.le_map_apply measurable_fst.aemeasurable _
    haveI : IsProbabilityMeasure (multLaw n) := by
      rw [← hfst D]; exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    have key : (κ D {p : (Fin n → Fin n → ℝ) × Hx | (K1 + K2) * (n : ℝ) ^ (-min a1 a2) * m <
        ‖p.2 - Bt D p.1‖}).toReal ≤ (κ D {p | K2 * (n : ℝ) ^ (-a2) * m <
          ‖p.2 - Zt D p.1‖}).toReal + (multLaw n {hm | K1 * (n : ℝ) ^ (-a1) * m <
          ‖Bt D hm - Zt D hm‖}).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hle)))
    linarith [hc.1, hc.2]
  haveI : IsProbabilityMeasure (sampleLaw M n) := by
    unfold sampleLaw; infer_instance
  have key : (sampleLaw M n {D | 1 / (n : ℝ) < (κ D {p | (K1 + K2) * (n : ℝ) ^ (-min a1 a2) *
      m < ‖p.2 - Bt D p.1‖}).toReal}).toReal ≤ (sampleLaw M n A).toReal +
      (sampleLaw M n B).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      ((measure_mono hsubD).trans (measure_union_le _ _))
  have hA' : (sampleLaw M n A).toReal ≤ 1 / (2 * (n : ℝ)) := hn1
  have hB' : (sampleLaw M n B).toReal ≤ 1 / (2 * (n : ℝ)) := hbad
  have := key.trans (add_le_add hA' hB')
  rw [hhalf] at this
  exact this
