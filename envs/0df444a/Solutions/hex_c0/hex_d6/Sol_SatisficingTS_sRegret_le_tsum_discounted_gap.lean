-- Prove2me | solution 1 for SatisficingTS.sRegret_le_tsum_discounted_gap
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:13:10.641643+00:00
-- url     : https://prove2.me/submissions/10d54921-c793-4540-95b0-294940c3b215

import Mathlib
import Definitions.hex_0f.hex_e3.Def_SatisficingTS_obs
import Definitions.hex_4d.hex_a2.Def_ThompsonTutorial_InfoRatio_meanReward
import Definitions.hex_7e.hex_c3.Def_SatisficingTS_supReward
import Definitions.hex_62.hex_eb.Def_SatisficingTS_sRegret
open MeasureTheory ThompsonTutorial.InfoRatio SatisficingTS
open scoped ENNReal

theorem solution
    {Ω Θ 𝒲 Ξ 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Θ) (W : ℕ → Ω → 𝒲) (ξ : Ω → Ξ) (g : 𝒜 → Θ → 𝒲 → 𝒴) (R : 𝒴 → ℝ)
    (ψ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) → Ξ → 𝒜) (Ã : Ω → 𝒜)
    (α D : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hRstar_int : Integrable (fun ω => supReward P W g R (θ ω)) P)
    (hRtilde_int : Integrable (fun ω => meanReward g R (P.map (W 0)) (Ã ω) (θ ω)) P)
    (hRt_int : ∀ t, Integrable (fun ω => R (obs ψ g θ W ξ t ω).2) P)
    (hsum : ∫⁻ ω, ∑' t, ENNReal.ofReal
        (α ^ t * |supReward P W g R (θ ω) - D - R (obs ψ g θ W ξ t ω).2|) ∂P ≠ ⊤)
    (hgood : ∫ ω, supReward P W g R (θ ω) ∂P - D ≤ ∫ ω, meanReward g R (P.map (W 0)) (Ã ω) (θ ω) ∂P) :
    Summable (fun t => α ^ t * (∫ ω, meanReward g R (P.map (W 0)) (Ã ω) (θ ω) ∂P
        - ∫ ω, R (obs ψ g θ W ξ t ω).2 ∂P)) ∧
      sRegret P θ W ξ g R ψ α D ≤
        ∑' t, α ^ t * (∫ ω, meanReward g R (P.map (W 0)) (Ã ω) (θ ω) ∂P
          - ∫ ω, R (obs ψ g θ W ξ t ω).2 ∂P) := by
  set F : ℕ → Ω → ℝ := fun t ω =>
    α ^ t * (supReward P W g R (θ ω) - D - R (obs ψ g θ W ξ t ω).2) with hF
  have hFint : ∀ t, Integrable (F t) P := fun t =>
    ((hRstar_int.sub (integrable_const D)).sub (hRt_int t)).const_mul _
  have hnorm : ∀ t ω, ‖F t ω‖ₑ = ENNReal.ofReal
      (α ^ t * |supReward P W g R (θ ω) - D - R (obs ψ g θ W ξ t ω).2|) := by
    intro t ω
    rw [Real.enorm_eq_ofReal_abs, hF, abs_mul, abs_of_nonneg (pow_nonneg hα0 t)]
  have hlt : ∑' t, ∫⁻ ω, ‖F t ω‖ₑ ∂P ≠ ⊤ := by
    rw [← lintegral_tsum (fun t => (hFint t).1.enorm)]
    simpa only [hnorm] using hsum
  have hsn : Summable fun t => ∫ ω, ‖F t ω‖ ∂P := by
    simp_rw [integral_norm_eq_lintegral_enorm (hFint _).1]
    exact ENNReal.summable_toReal hlt
  have hS := hasSum_integral_of_summable_integral_norm hFint hsn
  have hint : ∀ t, ∫ ω, F t ω ∂P = α ^ t * (∫ ω, supReward P W g R (θ ω) ∂P - D
      - ∫ ω, R (obs ψ g θ W ξ t ω).2 ∂P) := by
    intro t
    simp only [hF]
    have h1 : Integrable (fun ω => supReward P W g R (θ ω) - D) P :=
      hRstar_int.sub (integrable_const D)
    rw [integral_const_mul, integral_sub h1 (hRt_int t), integral_sub hRstar_int (integrable_const D)]
    simp
  set c := ∫ ω, meanReward g R (P.map (W 0)) (Ã ω) (θ ω) ∂P
    - ∫ ω, supReward P W g R (θ ω) ∂P + D with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hgeom : HasSum (fun t : ℕ => α ^ t * c) ((1 - α)⁻¹ * c) :=
    (hasSum_geometric_of_lt_one hα0 hα1).mul_right c
  have hT := hS.add hgeom
  have heq : (fun t => ∫ ω, F t ω ∂P + α ^ t * c) = fun t =>
      α ^ t * (∫ ω, meanReward g R (P.map (W 0)) (Ã ω) (θ ω) ∂P
        - ∫ ω, R (obs ψ g θ W ξ t ω).2 ∂P) := by
    funext t; rw [hint, hc]; ring
  rw [heq] at hT
  refine ⟨hT.summable, ?_⟩
  rw [hT.tsum_eq]
  have : sRegret P θ W ξ g R ψ α D = ∫ ω, ∑' t, F t ω ∂P := rfl
  rw [this]
  have := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hα1.le)) hc0
  linarith
