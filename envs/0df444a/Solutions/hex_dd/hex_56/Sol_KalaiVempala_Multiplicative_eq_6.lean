-- Prove2me | solution 1 for KalaiVempala.Multiplicative.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:58:39.659625+00:00
-- url     : https://prove2.me/submissions/9fc9ab07-d0ab-4ba0-8293-da2f47c76733

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_f4.hex_88.Def_KalaiVempala_Multiplicative_Setting
set_option autoImplicit false
open MeasureTheory OracleRO.ApproxFPL
namespace KalaiVempala.Multiplicative

noncomputable def ww {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ENNReal :=
  ENNReal.ofReal ((ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|)))

lemma ww_meas {n : ℕ} (ε : ℝ) : Measurable (ww (n := n) ε) := by
  unfold ww
  fun_prop

lemma ww_le {n : ℕ} (ε : ℝ) (hε : 0 < ε) (A : ℝ) (s : Fin n → ℝ) (hs : ∑ i, |s i| ≤ A) (q : Fin n → ℝ) :
    ww ε q ≤ ENNReal.ofReal (Real.exp (ε * A)) * ww ε (q - s) := by
  unfold ww
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ∑ i, |q i - s i| ≤ ∑ i, |q i| + ∑ i, |s i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact abs_sub _ _
  have hp : 0 ≤ (ε / 2) ^ n := by positivity
  have : Real.exp (ε * A) * ((ε / 2) ^ n * Real.exp (-(ε * ∑ i, |(q - s) i|)))
      = (ε / 2) ^ n * Real.exp (ε * A + -(ε * ∑ i, |(q - s) i|)) := by
    rw [Real.exp_add]; ring
  rw [this]
  apply mul_le_mul_of_nonneg_left _ hp
  apply Real.exp_le_exp.mpr
  simp only [Pi.sub_apply]
  have h3 : ε * ∑ i, |q i - s i| ≤ ε * (∑ i, |q i| + A) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  linarith

lemma ww_le' {n : ℕ} (ε : ℝ) (hε : 0 < ε) (A : ℝ) (s : Fin n → ℝ) (hs : ∑ i, |s i| ≤ A) (q : Fin n → ℝ) :
    ww ε (q - s) ≤ ENNReal.ofReal (Real.exp (ε * A)) * ww ε q := by
  have := ww_le (n := n) ε hε A (-s) (by simpa using hs) (q - s)
  simpa [sub_eq_add_neg] using this

lemma lint_law {n : ℕ} (ε : ℝ) (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) :
    ∫⁻ q, ENNReal.ofReal (g q) ∂(laplaceLaw n ε) = ∫⁻ q, ww ε q * ENNReal.ofReal (g q) := by
  have : laplaceLaw n ε = volume.withDensity (ww ε) := rfl
  rw [this, lintegral_withDensity_eq_lintegral_mul _ (ww_meas (n := n) ε) (by fun_prop)]
  rfl

lemma shift {n : ℕ} (ε : ℝ) (hε : 0 < ε) (A : ℝ) (s : Fin n → ℝ) (hs : ∑ i, |s i| ≤ A)
    (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) :
    (∫⁻ q, ENNReal.ofReal (g q) ∂(laplaceLaw n ε)
        ≤ ENNReal.ofReal (Real.exp (ε * A)) * ∫⁻ q, ENNReal.ofReal (g (q + s)) ∂(laplaceLaw n ε)) ∧
    (∫⁻ q, ENNReal.ofReal (g (q + s)) ∂(laplaceLaw n ε)
        ≤ ENNReal.ofReal (Real.exp (ε * A)) * ∫⁻ q, ENNReal.ofReal (g q) ∂(laplaceLaw n ε)) := by
  have hgs : Measurable (fun q => g (q + s)) := hg.comp (measurable_id.add_const s)
  rw [lint_law ε g hg, lint_law ε _ hgs]
  have e : ∫⁻ q, ww ε q * ENNReal.ofReal (g (q + s)) = ∫⁻ q, ww ε (q - s) * ENNReal.ofReal (g q) := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure (Fin n → ℝ)))
      (fun q => ww ε (q - s) * ENNReal.ofReal (g q)) s
    simpa using this
  have hm : Measurable (fun q => ww ε q * ENNReal.ofReal (g q)) :=
    (ww_meas ε).mul (ENNReal.measurable_ofReal.comp hg)
  have hm' : Measurable (fun q => ww ε (q - s) * ENNReal.ofReal (g q)) :=
    ((ww_meas ε).comp (measurable_id.sub_const s)).mul (ENNReal.measurable_ofReal.comp hg)
  rw [e]
  constructor
  · calc _ ≤ ∫⁻ q, ENNReal.ofReal (Real.exp (ε * A)) * (ww ε (q - s) * ENNReal.ofReal (g q)) := by
          apply lintegral_mono
          intro q
          beta_reduce
          rw [← mul_assoc]
          exact mul_le_mul_left (ww_le ε hε A s hs q) _
      _ = _ := lintegral_const_mul _ hm'
  · calc _ ≤ ∫⁻ q, ENNReal.ofReal (Real.exp (ε * A)) * (ww ε q * ENNReal.ofReal (g q)) := by
          apply lintegral_mono
          intro q
          beta_reduce
          rw [← mul_assoc]
          exact mul_le_mul_left (ww_le' ε hε A s hs q) _
      _ = _ := lintegral_const_mul _ hm

theorem main {n : ℕ} (Dset S : Set (Fin n → ℝ))
    (M : (Fin n → ℝ) → (Fin n → ℝ)) (hM : KalaiVempala.Additive.IsArgminOracle Dset M) (hMmeas : Measurable M)
    (Ddiam : ℝ) (hD : ∀ d ∈ Dset, ∀ d' ∈ Dset, ∑ i, |d i - d' i| ≤ Ddiam)
    (A : ℝ) (hA : ∀ x ∈ S, ∑ i, |x i| ≤ A)
    (hDnn : ∀ d ∈ Dset, ∀ i, 0 ≤ d i) (hSnn : ∀ x ∈ S, ∀ i, 0 ≤ x i)
    (s : ℕ → Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) (t : ℕ) (ht : 1 ≤ t) (hst : s t ∈ S) :
    ∫ p, M (prefixSum s (t - 1) + p) ⬝ᵥ s t ∂(laplaceLaw n ε) ≤
      Real.exp (ε * A) * ∫ p, M (prefixSum s t + p) ⬝ᵥ s t ∂(laplaceLaw n ε) := by
  set g : (Fin n → ℝ) → ℝ := fun p => M (prefixSum s (t - 1) + p) ⬝ᵥ s t with hgdef
  have hg : Measurable g := by
    simp only [hgdef, dotProduct]
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_pi_apply i).comp (hMmeas.comp (measurable_const.add measurable_id))).mul measurable_const
  have g0 : ∀ p, 0 ≤ g p := fun p =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hDnn _ (hM _).1 i) (hSnn _ hst i)
  have hps : prefixSum s t = prefixSum s (t - 1) + s t := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp [prefixSum, Finset.sum_Icc_succ_top, Nat.le_add_left]
  have hg2 : (fun p => M (prefixSum s t + p) ⬝ᵥ s t) = fun p => g (p + s t) := by
    funext p
    simp only [hgdef]
    rw [hps, show prefixSum s (t - 1) + s t + p = prefixSum s (t - 1) + (p + s t) by abel]
  rw [hg2]
  obtain ⟨h1, h2⟩ := shift ε hε A (s t) (hA _ hst) g hg
  have g0' : ∀ p, 0 ≤ g (p + s t) := fun p => g0 _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall g0) hg.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall g0')
      (hg.comp (measurable_id.add_const _)).aestronglyMeasurable]
  set a := ∫⁻ q, ENNReal.ofReal (g q) ∂(laplaceLaw n ε)
  set b := ∫⁻ q, ENNReal.ofReal (g (q + s t)) ∂(laplaceLaw n ε)
  by_cases hb : b = ⊤
  · have : a = ⊤ := by
      rw [hb] at h2
      rcases ENNReal.mul_eq_top.mp (top_le_iff.mp h2) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · simp at h
    rw [hb, this]; simp only [ENNReal.toReal_top, mul_zero, le_refl]
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) h1
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

end KalaiVempala.Multiplicative

theorem solution {n : ℕ} (Dset S : Set (Fin n → ℝ))
    (M : (Fin n → ℝ) → (Fin n → ℝ)) (hM : KalaiVempala.Additive.IsArgminOracle Dset M) (hMmeas : Measurable M)
    (Ddiam : ℝ) (hD : ∀ d ∈ Dset, ∀ d' ∈ Dset, ∑ i, |d i - d' i| ≤ Ddiam)
    (A : ℝ) (hA : ∀ x ∈ S, ∑ i, |x i| ≤ A)
    (hDnn : ∀ d ∈ Dset, ∀ i, 0 ≤ d i) (hSnn : ∀ x ∈ S, ∀ i, 0 ≤ x i)
    (s : ℕ → Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) (t : ℕ) (ht : 1 ≤ t) (hst : s t ∈ S) :
    ∫ p, M (OracleRO.ApproxFPL.prefixSum s (t - 1) + p) ⬝ᵥ s t ∂(KalaiVempala.Multiplicative.laplaceLaw n ε) ≤
      Real.exp (ε * A) * ∫ p, M (OracleRO.ApproxFPL.prefixSum s t + p) ⬝ᵥ s t ∂(KalaiVempala.Multiplicative.laplaceLaw n ε) :=
  KalaiVempala.Multiplicative.main Dset S M hM hMmeas Ddiam hD A hA hDnn hSnn s ε hε t ht hst
