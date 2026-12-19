-- Prove2me | solution 1 for UniformKIV.theorem_1_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:23:23.361677+00:00
-- url     : https://prove2.me/submissions/5601859a-51ef-4ab0-8887-833a03c82ceb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_00.hex_1c.Thm_UniformKIV_asymptotic_quantile_comparisons_v2
import Theorems.hex_48.hex_7f.Thm_UniformKIV_quantile_comparison_inference
import Theorems.hex_aa.hex_95.Thm_UniformKIV_eventually_log_calibration
open scoped InnerProductSpace
open UniformKIV MeasureTheory ProbabilityTheory Filter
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
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4)
    (χ : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      IsValidSet (sampleLaw M n) (fun D => confSet M n D (μ n) (lam n) χ) M.h0 χ (C / n) ∧
      IsSharpSet (sampleLaw M n) (fun D => confSet M n D (μ n) (lam n) χ)
        (fun D => hHat M n D (μ n) (lam n)) M.h0 χ (2 / Real.log n) (C / n) := by
  obtain ⟨a,K,d,l,u,ha,hK,hd⟩ := asymptotic_quantile_comparisons_v2 M κx κz σbar σlow hM hNF
    α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime
    hA3 hD1 hbias hTable2 hTable3 χ hχ0 hχ1
  have hratio := hd.mono (fun n hh => hh.2.1)
  have hcal := eventually_log_calibration d d l a K ha hK (hd.mono fun n hh => hh.1)
    hratio hratio
  refine ⟨3, eventually_atTop.1 ?_⟩
  filter_upwards [hd, hcal, eventually_ge_atTop (2 : ℕ)] with n hn hc hn2
  obtain ⟨_,_,⟨E,hE,ht⟩,hlo,hhi⟩ := hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  letI : IsProbabilityMeasure M.P := hM.1
  letI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  have hyp := quantile_comparison_inference (sampleLaw M n) (fun D => hHat M n D (μ n) (lam n))
    M.h0 (fun D => tHat M n D (μ n) (lam n) χ) (Real.sqrt n) (1/Real.log n) χ (1/(n:ℝ))
    (d n) (d n) (l n) (l n) (u n) hs (by positivity) hc.2.2 le_rfl hc.1
    ((div_le_iff₀ hc.1).1 hc.2.1) E hE ht hlo hhi
  simpa only [mul_one_div, confSet] using hyp
