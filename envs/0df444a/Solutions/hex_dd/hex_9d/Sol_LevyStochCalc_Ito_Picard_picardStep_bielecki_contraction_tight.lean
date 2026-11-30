-- Prove2me | solution 1 for LevyStochCalc.Ito.Picard.picardStep_bielecki_contraction_tight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:31:46.97324+00:00
-- url     : https://prove2.me/submissions/e6046e7d-b065-44c0-8d32-667a294ac8b3

import Definitions.hex_99.hex_75.Def_LevyStochCalc_Ito_PicardBieleckiContraction_F000
import Theorems.hex_b2.hex_5b.Thm_LevyStochCalc_Ito_Picard_picardStep_diff_lintegral_sum_sq_le
import Theorems.hex_6b.hex_d8.Thm_LevyStochCalc_Ito_Picard_picardStep_drift_diff_lintegral_sq_bound
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace LevyStochCalc.Ito.Picard
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]
set_option maxHeartbeats 4000000 in
theorem _root_.solution
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν]
    {n d : ℕ}
    (W : LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion P d)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (ℱ : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (W.W j) ℱ)
    (hℱN : LevyStochCalc.Poisson.IsPoissonFiltration N ℱ)
    (coeffs : LevyStochCalc.Ito.Setting.JumpDiffusionCoeffs n d E)
    {L : ℝ} (hL_nn : 0 ≤ L)
    (h_μ_lip : ∀ s : ℝ, ∀ x₁ x₂ : Fin n → ℝ, ∀ i : Fin n,
      |coeffs.μ s x₁ i - coeffs.μ s x₂ i| ≤ L * ‖x₁ - x₂‖)
    (X Y : ℝ → Ω → (Fin n → ℝ))
    (x₀ : Fin n → ℝ)
    (T : ℝ) (_hT : 0 < T)
    (h_σ_meas_X : ∀ i : Fin n, ∀ j : Fin d,
      Measurable (Function.uncurry (fun ω s => coeffs.σ s (X s ω) i j)))
    (h_σ_progMeas_X : ∀ i : Fin n, ∀ j : Fin d,
        Probability.ProgressivelyMeasurable ℱ
          (fun ω s => coeffs.σ s (X s ω) i j))
    (h_σ_sq_X : ∀ i : Fin n, ∀ j : Fin d, ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        (‖coeffs.σ s (X s ω) i j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (h_γ_meas_X : ∀ i : Fin n,
      Measurable (fun (p : Ω × ℝ × E) => coeffs.γ p.2.1 (X p.2.1 p.1) p.2.2 i))
    (h_γ_progMeas_X : ∀ i : Fin n,
        Probability.MarkedProgressivelyMeasurable ℱ
          (fun ω s e => coeffs.γ s (X s ω) e i))
    (h_γ_sq_X : ∀ i : Fin n, ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
        (‖coeffs.γ s (X s ω) e i‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (h_σ_meas_Y : ∀ i : Fin n, ∀ j : Fin d,
      Measurable (Function.uncurry (fun ω s => coeffs.σ s (Y s ω) i j)))
    (h_σ_progMeas_Y : ∀ i : Fin n, ∀ j : Fin d,
        Probability.ProgressivelyMeasurable ℱ
          (fun ω s => coeffs.σ s (Y s ω) i j))
    (h_σ_sq_Y : ∀ i : Fin n, ∀ j : Fin d, ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        (‖coeffs.σ s (Y s ω) i j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (h_γ_meas_Y : ∀ i : Fin n,
      Measurable (fun (p : Ω × ℝ × E) => coeffs.γ p.2.1 (Y p.2.1 p.1) p.2.2 i))
    (h_γ_progMeas_Y : ∀ i : Fin n,
        Probability.MarkedProgressivelyMeasurable ℱ
          (fun ω s e => coeffs.γ s (Y s ω) e i))
    (h_γ_sq_Y : ∀ i : Fin n, ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
        (‖coeffs.γ s (Y s ω) e i‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (h_drift_bound_ae : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      (∑ i : Fin n, ((picardStep_drift (E := E) coeffs X x₀ t ω
          - picardStep_drift coeffs Y x₀ t ω) i) ^ 2)
        ≤ (n : ℝ) * L ^ 2 * t *
            ∫ s in Set.Icc (0 : ℝ) t, ‖X s ω - Y s ω‖ ^ 2)
    (h_drift_inner_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P, 0 ≤
      ∫ s in Set.Icc (0 : ℝ) t, ‖X s ω - Y s ω‖ ^ 2)
    (h_σ_step_bound_tight : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ ω, ENNReal.ofReal (∑ i : Fin n,
        ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
          - picardStep_diffusion W ℱ hℱW coeffs Y h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2) ∂P
      ≤ ENNReal.ofReal ((n : ℝ) * L ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) t, ‖X s ω - Y s ω‖ ^ 2) ∂P)
    (h_γ_step_bound_tight : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∫⁻ ω, ENNReal.ofReal (∑ i : Fin n,
        ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
          - picardStep_jump N ℱ hℱN coeffs Y h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2) ∂P
      ≤ ENNReal.ofReal ((n : ℝ) * L ^ 2) *
          ∫⁻ ω, ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) t, ‖X s ω - Y s ω‖ ^ 2) ∂P)
    (h_drift_ofReal_aemeas : ∀ t : ℝ, AEMeasurable (fun ω : Ω => ENNReal.ofReal
      (∑ i : Fin n, ((picardStep_drift (E := E) coeffs X x₀ t ω
          - picardStep_drift coeffs Y x₀ t ω) i) ^ 2)) P)
    (h_diff_ofReal_aemeas : ∀ t : ℝ, AEMeasurable (fun ω : Ω => ENNReal.ofReal
      (∑ i : Fin n, ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
          - picardStep_diffusion W ℱ hℱW coeffs Y
              h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2)) P)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, ENNReal.ofReal (∑ i : Fin n,
      ((picardStep W N ℱ hℱW hℱN coeffs X x₀
          h_σ_meas_X h_σ_progMeas_X h_σ_sq_X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
        - picardStep W N ℱ hℱW hℱN coeffs Y x₀
          h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y
            h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2) ∂P
    ≤ ENNReal.ofReal (3 * (n : ℝ) * L ^ 2 * (T + 2)) *
        ∫⁻ ω, ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) t,
          ‖X s ω - Y s ω‖ ^ 2) ∂P := by
  obtain ⟨ht_nn, ht_le⟩ := ht
  have h_drift := picardStep_drift_diff_lintegral_sq_bound (E := E) P coeffs hL_nn h_μ_lip
    X Y x₀ t ht_nn (h_drift_bound_ae t ⟨ht_nn, ht_le⟩) (h_drift_inner_nn t ⟨ht_nn, ht_le⟩)
  have h_σ := h_σ_step_bound_tight t ⟨ht_nn, ht_le⟩
  have h_γ := h_γ_step_bound_tight t ⟨ht_nn, ht_le⟩
  have h_triangle' := picardStep_diff_lintegral_sum_sq_le W N ℱ hℱW hℱN coeffs X Y x₀
    h_σ_meas_X h_σ_progMeas_X h_σ_sq_X
    h_γ_meas_X h_γ_progMeas_X h_γ_sq_X
    h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y
    h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t
  set Iω : ℝ≥0∞ :=
    ∫⁻ ω, ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) t,
      ‖X s ω - Y s ω‖ ^ 2) ∂P with hIω_def
  set Bnt_drift : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) * L ^ 2 * t) with hBnt_drift_def
  set Bnt_σγ : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) * L ^ 2) with hBnt_σγ_def
  have h_split_2 : ∫⁻ ω, (ENNReal.ofReal
        (∑ i : Fin n,
          ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
            - picardStep_diffusion W ℱ hℱW coeffs Y h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2)
        + ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                - picardStep_jump N ℱ hℱN coeffs Y
                    h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2)) ∂P
      = (∫⁻ ω, ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
                - picardStep_diffusion W ℱ hℱW coeffs Y
                    h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2) ∂P)
        + ∫⁻ ω, ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                - picardStep_jump N ℱ hℱN coeffs Y
                    h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2) ∂P :=
    MeasureTheory.lintegral_add_left' (h_diff_ofReal_aemeas t) _
  have h_split_1 : ∫⁻ ω, (ENNReal.ofReal
        (∑ i : Fin n,
          ((picardStep_drift coeffs X x₀ t ω - picardStep_drift coeffs Y x₀ t ω) i) ^ 2)
        + (ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
                - picardStep_diffusion W ℱ hℱW coeffs Y
                    h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2)
          + ENNReal.ofReal
              (∑ i : Fin n,
                ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                  - picardStep_jump N ℱ hℱN coeffs Y
                      h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2))) ∂P
      = (∫⁻ ω, ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_drift coeffs X x₀ t ω
                - picardStep_drift coeffs Y x₀ t ω) i) ^ 2) ∂P)
        + ∫⁻ ω, (ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
                - picardStep_diffusion W ℱ hℱW coeffs Y
                    h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2)
          + ENNReal.ofReal
              (∑ i : Fin n,
                ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                  - picardStep_jump N ℱ hℱN coeffs Y
                      h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2)) ∂P :=
    MeasureTheory.lintegral_add_left' (h_drift_ofReal_aemeas t) _
  have h_triangle_split :
      ∫⁻ ω, 3 * (ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_drift coeffs X x₀ t ω - picardStep_drift coeffs Y x₀ t ω) i) ^ 2)
          + ENNReal.ofReal
              (∑ i : Fin n,
                ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
                  - picardStep_diffusion W ℱ hℱW coeffs Y
                      h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2)
          + ENNReal.ofReal
              (∑ i : Fin n,
                ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                  - picardStep_jump N ℱ hℱN coeffs Y
                      h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2)) ∂P
      = 3 * ((∫⁻ ω, ENNReal.ofReal
              (∑ i : Fin n,
                ((picardStep_drift coeffs X x₀ t ω
                  - picardStep_drift coeffs Y x₀ t ω) i) ^ 2) ∂P)
            + (∫⁻ ω, ENNReal.ofReal
                  (∑ i : Fin n,
                    ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
                      - picardStep_diffusion W ℱ hℱW coeffs Y
                          h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2) ∂P)
            + ∫⁻ ω, ENNReal.ofReal
                (∑ i : Fin n,
                  ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                    - picardStep_jump N ℱ hℱN coeffs Y
                        h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2) ∂P) := by
    rw [MeasureTheory.lintegral_const_mul' _ _ (by norm_num)]
    congr 1
    rw [show (fun ω => ENNReal.ofReal (∑ i, ((picardStep_drift coeffs X x₀ t ω
            - picardStep_drift coeffs Y x₀ t ω) i) ^ 2)
        + ENNReal.ofReal (∑ i, ((picardStep_diffusion W ℱ hℱW coeffs X
            h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
            - picardStep_diffusion W ℱ hℱW coeffs Y h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2)
        + ENNReal.ofReal (∑ i,
            ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
            - picardStep_jump N ℱ hℱN coeffs Y h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2))
      = (fun ω => ENNReal.ofReal (∑ i, ((picardStep_drift coeffs X x₀ t ω
            - picardStep_drift coeffs Y x₀ t ω) i) ^ 2)
        + (ENNReal.ofReal (∑ i, ((picardStep_diffusion W ℱ hℱW coeffs X
            h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
            - picardStep_diffusion W ℱ hℱW coeffs Y h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2)
          + ENNReal.ofReal (∑ i,
              ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
              - picardStep_jump N ℱ hℱN coeffs Y
                  h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2))) from by
      funext ω; rw [add_assoc]]
    rw [h_split_1, h_split_2, add_assoc]
  have h_sum_bound :
      (∫⁻ ω, ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_drift coeffs X x₀ t ω
                - picardStep_drift coeffs Y x₀ t ω) i) ^ 2) ∂P)
        + (∫⁻ ω, ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
                - picardStep_diffusion W ℱ hℱW coeffs Y
                    h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2) ∂P)
        + (∫⁻ ω, ENNReal.ofReal
            (∑ i : Fin n,
              ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                - picardStep_jump N ℱ hℱN coeffs Y
                    h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2) ∂P)
      ≤ Bnt_drift * Iω + Bnt_σγ * Iω + Bnt_σγ * Iω :=
    add_le_add (add_le_add h_drift h_σ) h_γ
  have h_nL2_nn : (0 : ℝ) ≤ (n : ℝ) * L ^ 2 :=
    mul_nonneg (Nat.cast_nonneg n) (sq_nonneg L)
  have h_nL2t_nn : (0 : ℝ) ≤ (n : ℝ) * L ^ 2 * t :=
    mul_nonneg h_nL2_nn ht_nn
  have h_T2_nn : (0 : ℝ) ≤ T + 2 := by linarith [(le_trans ht_nn ht_le)]
  have h_nL2_T2_nn : (0 : ℝ) ≤ (n : ℝ) * L ^ 2 * (T + 2) :=
    mul_nonneg h_nL2_nn h_T2_nn
  have h_Bnt_combine : Bnt_drift + Bnt_σγ + Bnt_σγ
      ≤ ENNReal.ofReal ((n : ℝ) * L ^ 2 * (T + 2)) := by
    rw [show Bnt_drift + Bnt_σγ + Bnt_σγ
          = ENNReal.ofReal ((n : ℝ) * L ^ 2 * t + (n : ℝ) * L ^ 2 + (n : ℝ) * L ^ 2) from by
      rw [hBnt_drift_def, hBnt_σγ_def]
      rw [← ENNReal.ofReal_add h_nL2t_nn h_nL2_nn,
          ← ENNReal.ofReal_add (add_nonneg h_nL2t_nn h_nL2_nn) h_nL2_nn]]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_eq : (n : ℝ) * L ^ 2 * t + (n : ℝ) * L ^ 2 + (n : ℝ) * L ^ 2
                = (n : ℝ) * L ^ 2 * (t + 2) := by ring
    rw [h_eq]
    have h_mono : (n : ℝ) * L ^ 2 * (t + 2) ≤ (n : ℝ) * L ^ 2 * (T + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) h_nL2_nn
    exact h_mono
  calc ∫⁻ ω, ENNReal.ofReal (∑ i : Fin n,
        ((picardStep W N ℱ hℱW hℱN coeffs X x₀
            h_σ_meas_X h_σ_progMeas_X h_σ_sq_X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
          - picardStep W N ℱ hℱW hℱN coeffs Y x₀
            h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y
              h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2) ∂P
      ≤ ∫⁻ ω, 3 *
          (ENNReal.ofReal (∑ i : Fin n,
              ((picardStep_drift coeffs X x₀ t ω - picardStep_drift coeffs Y x₀ t ω) i) ^ 2)
            + ENNReal.ofReal (∑ i : Fin n,
                ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
                  - picardStep_diffusion W ℱ hℱW coeffs Y
                      h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2)
            + ENNReal.ofReal (∑ i : Fin n,
                ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                  - picardStep_jump N ℱ hℱN coeffs Y
                      h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2))
          ∂P := h_triangle'
    _ = 3 * ((∫⁻ ω, ENNReal.ofReal
              (∑ i : Fin n,
                ((picardStep_drift coeffs X x₀ t ω
                  - picardStep_drift coeffs Y x₀ t ω) i) ^ 2) ∂P)
            + (∫⁻ ω, ENNReal.ofReal
                  (∑ i : Fin n,
                    ((picardStep_diffusion W ℱ hℱW coeffs X h_σ_meas_X h_σ_progMeas_X h_σ_sq_X t ω
                      - picardStep_diffusion W ℱ hℱW coeffs Y
                          h_σ_meas_Y h_σ_progMeas_Y h_σ_sq_Y t ω) i) ^ 2) ∂P)
            + ∫⁻ ω, ENNReal.ofReal
                (∑ i : Fin n,
                  ((picardStep_jump N ℱ hℱN coeffs X h_γ_meas_X h_γ_progMeas_X h_γ_sq_X t ω
                    - picardStep_jump N ℱ hℱN coeffs Y
                        h_γ_meas_Y h_γ_progMeas_Y h_γ_sq_Y t ω) i) ^ 2) ∂P) :=
        h_triangle_split
    _ ≤ 3 * (Bnt_drift * Iω + Bnt_σγ * Iω + Bnt_σγ * Iω) :=
        mul_le_mul_of_nonneg_left h_sum_bound (by exact bot_le)
    _ = 3 * (Bnt_drift + Bnt_σγ + Bnt_σγ) * Iω := by ring
    _ ≤ 3 * ENNReal.ofReal ((n : ℝ) * L ^ 2 * (T + 2)) * Iω := by
        gcongr
    _ = ENNReal.ofReal (3 * ((n : ℝ) * L ^ 2 * (T + 2))) * Iω := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 from by rw [ENNReal.ofReal_ofNat]]
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    _ = ENNReal.ofReal (3 * (n : ℝ) * L ^ 2 * (T + 2)) * Iω := by ring_nf
end LevyStochCalc.Ito.Picard
