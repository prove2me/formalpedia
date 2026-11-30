-- Prove2me | solution 1 for AvramDividend.Classical.avram_ripple_original_finitecap_true_stopped_ito_cash_integrable_L1_witness
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-22T19:32:33.35902+00:00
-- url     : https://prove2.me/submissions/ea938bce-2746-44e4-b6a3-994ac239a3fe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_31.hex_01.Thm_AvramDividend_Classical_avram_ga_original_positive_clock_cash_source_integrability_certificate
import Theorems.hex_83.hex_75.Thm_AvramDividend_Classical_avram_ga_original_upper_centred_grid_integrable_L1_limit
import Theorems.hex_51.hex_dd.Thm_AvramDividend_Classical_avram_ripple_original_ruinclipped_finitecap_fullphysical_Ito_Stieltjes_cash_mesh_vanishing_signed_error
import Theorems.hex_bd.hex_10.Thm_AvramDividend_Classical_avram_ripple_public_original_Gaussian_physical_cash_L1_ae_bridge_finite
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hFiniteCap : C ≠ ⊤)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0)) (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) - w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) (σ : ℕ → Ω → ℝ≥0)
    (hσstop : ∀ k, IsStoppingTime 𝓕.rightCont (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hσle : ∀ k ω, σ k ω ≤ τ ω) :
    ∀ k (ρ : Ω → ℝ≥0) (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
      (hρle : ∀ ω, ρ ω ≤ σ k ω) (δ : ℝ) (hδ : 0 < δ) (hFloor : ∀ ω (t : ℝ≥0), 0 < t → t < ρ ω →
        δ ≤ riskProcess X x D t ω),
    ∀ (j : ℕ),
      let M : ℕ → Ω → ℝ := fun m ω =>
        let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
        let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
        let a : ℝ := δ / 2
        let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
        let Y : ℕ → Ω → ℝ := fun i η => x + X.X (s i) η - rightLimit D (s i) η
        let Z : ℕ → Ω → ℝ := fun i η => X.X (s i + Δ) η - X.X (s i) η - (Δ : ℝ) * X.c
        let G : ℕ → Ω → ℝ := fun i η =>
          if s i < ρ η then Real.exp (-(q * (s i : ℝ))) * (if Y i η ≤ b then deriv w (Y i η) else 1)
          else 0
        let H : ℕ → Ω → ℝ := fun i η =>
          if s i < ρ η then (1 / 2 : ℝ) * Real.exp (-(q * (s i : ℝ))) *
            (if Y i η ≤ b then iteratedDeriv 2 w (Y i η) else 0)
          else 0
        (Finset.range (m + 1)).sum (fun i => G i ω * Z i ω + H i ω *
            (Z i ω ^ 2 - (Δ : ℝ) * X.σ ^ 2))
      let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
      let F : Ω → ℝ := fun ω =>
          if ρ ω = 0 then w x else
            Real.exp (-(q * (ρ ω : ℝ))) * w (riskProcess X x D (ρ ω) ω) +
            (∫⁻ z in paymentTimes (ruinTime X x D ω) ∩ Iio (ρ ω : ℝ),
              ENNReal.ofReal (Real.exp (-(q * z)))
              ∂(dividendMeasure D ω)).toReal
      let Occ : Ω → ℝ := fun ω =>
          ∫ t in Ioo (0 : ℝ) (n : ℝ),
            if t < (ρ ω : ℝ) ∧ b < riskProcess X x D (Real.toNNReal t) ω
            then (1 : ℝ) else 0 ∂volume
      let A : Set Ω := {ω : Ω | 0 < ρ ω}
      ∃ N : Ω → ℝ,
        Integrable N P ∧
        (∀ᵐ ω ∂(P.restrict A),
          F ω - w x ≤
            N ω + ((w C.toReal - w b) - (C.toReal - b)) +
              max X.c 0 * Occ ω) ∧
        Tendsto (fun m => ∫ ω in A, |N ω - M m ω| ∂P)
          atTop (nhds (0 : ℝ))  := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro k ρ hρstop hρle δ hδ hFloor j M b F Occ A
  obtain ⟨hA, hFI, hMI, hOI⟩ : MeasurableSet A ∧ Integrable F P ∧
      (∀ m, Integrable (M m) P) ∧ IntegrableOn Occ A P := by
    apply avram_ga_original_positive_clock_cash_source_integrability_certificate
      (X := X) (P := P) (x := x) (w := w) (C := C) (q := q)
      (D := D) (n := n) (τ := τ) (σ := σ) <;> assumption
  obtain ⟨N, hNI, hIntDiff, hGlobalL1⟩ : ∃ N : Ω → ℝ, Integrable N P ∧
      (∀ m, Integrable (fun ω => |N ω - M m ω|) P) ∧
      Tendsto (fun m => ∫ ω, |N ω - M m ω| ∂P) atTop (nhds (0 : ℝ)) := by
    apply avram_ga_original_upper_centred_grid_integrable_L1_limit
      (X := X) (P := P) (x := x) (w := w) (C := C) (q := q)
      (D := D) (n := n) (τ := τ) (σ := σ) <;> assumption
  obtain ⟨E, hEI, hEpos, hEL1, hCash⟩ : ∃ E : ℕ → Ω → ℝ,
      (∀ m, Integrable (E m) (P.restrict A)) ∧
      (∀ m, ∀ᵐ ω ∂(P.restrict A), 0 ≤ E m ω) ∧
      Tendsto (fun m => ∫ ω in A, E m ω ∂P) atTop (nhds (0 : ℝ)) ∧
      (∀ m, ∀ᵐ ω ∂(P.restrict A), F ω - w x -
        (((w C.toReal - w b) - (C.toReal - b)) + max X.c 0 * Occ ω) ≤
        M m ω + E m ω) := by
    apply avram_ripple_original_ruinclipped_finitecap_fullphysical_Ito_Stieltjes_cash_mesh_vanishing_signed_error
      (X := X) (P := P) (x := x) (w := w) (C := C) (q := q)
      (D := D) (n := n) (τ := τ) (σ := σ) <;> assumption
  obtain ⟨hAE, hResL1⟩ :=
    avram_ripple_public_original_Gaussian_physical_cash_L1_ae_bridge_finite
      P A hA F N Occ M E (w x)
      ((w C.toReal - w b) - (C.toReal - b)) (max X.c 0)
      hFI hMI hOI hNI hEI hEpos hEL1 hGlobalL1 hCash
  exact ⟨N, hNI, hAE, hResL1⟩
