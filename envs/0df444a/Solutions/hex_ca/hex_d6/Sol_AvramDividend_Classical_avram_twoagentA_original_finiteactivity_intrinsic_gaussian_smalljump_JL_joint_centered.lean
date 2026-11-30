-- Prove2me | solution 1 for AvramDividend.Classical.avram_twoagentA_original_finiteactivity_intrinsic_gaussian_smalljump_JL_joint_centered
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-22T11:09:35.091734+00:00
-- url     : https://prove2.me/submissions/efdf016e-07b3-4c15-bf35-34cfb79f5bfb

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_33.hex_b0.Def_AvramDividend_Classical_avram_p4_h_gaussian_intrinsic_truncated_residual
import Definitions.hex_66.hex_a1.Def_AvramDividend_Classical_avram_p4_h_gaussian_intrinsic_small_band_compensated
import Theorems.hex_20.hex_11.Thm_AvramDividend_Classical_avram_jump6_original_bounded_clock_continuous_gaussian_smallmark_both_eventwise_centered
import Theorems.hex_1a.hex_f9.Thm_AvramDividend_Classical_avram_twoagentA_original_ruinclip_fullnu_joint_Taylor_finite_annuli_centered
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (q : ℝ) (hq : 0 ≤ q)
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω =
      (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτbound : ∀ ω, τ ω ≤ (n : ℝ≥0))
    (Cband u v δ : ℝ)
    (hwCb : ContDiffOn ℝ 2 w (Ioo 0 Cband))
    (hu : 0 < u) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (huv : u + δ < v) (hv : v < Cband)
    (S : Finset ℕ) (η : ℕ → ℝ)
    (hη : ∀ i, 0 < η i ∧ η i < 1) :
    let T : ℝ≥0 := (n : ℝ≥0)
    let a : (ℝ≥0 × Ω) → ℝ := fun p =>
      if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then
        (1 : ℝ) else 0) * H p
    let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {s : ℝ≥0 | 0 < s ∧ X.X s ω -
        Function.leftLim (fun t : ℝ≥0 => X.X t ω) s ≠ 0}).map
        (fun s : ℝ≥0 => (s, X.X s ω -
          Function.leftLim (fun t : ℝ≥0 => X.X t ω) s)))
    let μT : Measure ℝ≥0 :=
      ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal
    let J : (Ω → ℝ≥0) → Ω → ℝ := fun ρ ω =>
      (∫ p, (if p.1 ≤ ρ ω then GW ((p.1, ω), p.2) else 0) ∂(NX ω)) -
      (∫ t, ∫ z,
        (if t ≤ ρ ω then GW ((t, ω), z) else 0)
        ∂(X.ν.restrict (Iio (0 : ℝ))) ∂μT)
    let K : ℕ → Ω → (ℝ≥0 × ℝ) → ℝ := fun i ω p =>
      if p.1 ≤ T ∧ p.2 ∈ Ioo (-1 : ℝ) (-(η i)) then
        Real.exp (-(q * (p.1 : ℝ))) *
          (if Y (p.1, ω) ∈ Icc (u + δ) v then
            deriv w (Y (p.1, ω)) * p.2 else 0) else 0
    let L : ℕ → Ω → ℝ := fun i ω =>
      (∫ p, (if p.1 ≤ τ ω then K i ω p else 0) ∂(NX ω)) -
      (∫ t, ∫ z, (if t ≤ τ ω then K i ω (t,z) else 0)
        ∂(X.ν.restrict (Iio (0 : ℝ))) ∂μT)
    ∃ (G Jsmall : ℝ≥0 → Ω → ℝ),
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Tendsto (fun k : ℕ =>
          avram_p4_h_gaussian_intrinsic_truncated_residual X k t ω)
          atTop (𝓝 (G t ω))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Tendsto (fun k : ℕ =>
          avram_p4_h_gaussian_intrinsic_small_band_compensated X k t ω)
          atTop (𝓝 (Jsmall t ω))) ∧
      Integrable (fun ω =>
        (G (τ ω) ω + Jsmall (τ ω) ω) +
          (J τ ω + ∑ i ∈ S, L i ω)) P ∧
      (∫ ω, (G (τ ω) ω + Jsmall (τ ω) ω) +
          (J τ ω + ∑ i ∈ S, L i ω) ∂P) = 0 := by
  classical
  have hJump :=
    avram_twoagentA_original_ruinclip_fullnu_joint_Taylor_finite_annuli_centered
      X x D hD w hw_cont hw_neg q hq n τ hτeq hτstop
      Cband u v δ hwCb hu hδ hδ1 huv hv S η hη
  obtain ⟨G, Jsmall, hGcont, hGsrc, hJsrc, hGI, hJI, hCond⟩ :=
    avram_jump6_original_bounded_clock_continuous_gaussian_smallmark_both_eventwise_centered
      X hX hFinite n hn τ hτstop hτbound
  have hGJ : Integrable (fun ω => G (τ ω) ω + Jsmall (τ ω) ω) P :=
    hGI.add hJI
  have hZero := hCond Set.univ (by simp)
  simp only [Measure.restrict_univ] at hZero
  have hGJZero :
      (∫ ω, G (τ ω) ω + Jsmall (τ ω) ω ∂P) = 0 := by
    rw [integral_add hGI hJI, hZero.1, hZero.2]
    norm_num
  have hCombine (F H : Ω → ℝ)
      (hF : Integrable F P) (hH : Integrable H P)
      (hFzero : (∫ ω, F ω ∂P) = 0)
      (hHzero : (∫ ω, H ω ∂P) = 0) :
      Integrable (fun ω => F ω + H ω) P ∧
      (∫ ω, F ω + H ω ∂P) = 0 := by
    refine ⟨hF.add hH, ?_⟩
    rw [integral_add hF hH, hFzero, hHzero]
    norm_num
  exact ⟨G, Jsmall, hGsrc, hJsrc,
    hCombine _ _ hGJ hJump.1 hGJZero hJump.2⟩

