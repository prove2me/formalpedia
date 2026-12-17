-- Prove2me | solution 1 for Young.Hybrid.lintegral_shifted_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:26:06.047938+00:00
-- url     : https://prove2.me/submissions/4440c0cb-776a-4606-8a18-94c9e5d930e0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Theorems.hex_f5.hex_2f.Thm_Young_Hybrid_integral_env_le
import Theorems.hex_23.hex_80.Thm_Young_Hybrid_inv_sq_le_envW
import Mathlib

/-!
# Averaging a block-bounded function against a decaying envelope (blueprint, Prop. 5.5 Step 8)

If `G ≥ 0` is continuous and `∫_a^{a+s} G ≤ D` for every `a`, then
`∫ G(t) (1 + |t|/s)^{-2} dt ≤ 4D` (`integral_env_le`). In `S_∞` this is what turns the separation
frequency `τ` into the gain `T/U`: the `τ`-average of `w(|t − τ|/T)` is `≪ (T/U)(1 + |t|/U)^{-2}`.
-/

open Finset MeasureTheory Filter Topology

namespace Young.Hybrid



theorem envW_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < envW s t := by
  unfold envW; positivity



















end Young.Hybrid



open Finset MeasureTheory Filter Topology
open Young
open Young.Hybrid

/-- **Averaging the shifted weight.** Let `G ≥ 0` be continuous with `∫_a^{a+s} G ≤ D` for all
`a`, let `0 ≤ W ≤ B` be continuous and vanish on `|t| ≥ 2T`, and let `0 ≤ m(η) ≤ μ (1+|η|)^{-2}`.
If `4T ≤ s` and `c ≤ s`, then `∫ m(η) ∫ W(t − cη) G(t) dt dη ≤ 64 B μ (T/c) D`. -/
theorem solution {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) {s D : ℝ}
    (hblock : ∀ a, ∫ t in a..a + s, G t ≤ D) {W : ℝ → ℝ} (hW : Continuous W)
    (hW0 : ∀ t, 0 ≤ W t) {B T : ℝ} (hT : 0 < T) (hWB : ∀ t, W t ≤ B)
    (hWs : ∀ t, 2 * T ≤ |t| → W t = 0) {m : ℝ → ℝ} (hm : Measurable m) (hm0 : ∀ η, 0 ≤ m η)
    {μ : ℝ} (hmμ : ∀ η, m η ≤ μ * ((1 + |η|) ^ 2)⁻¹) {c : ℝ} (hc : 0 < c) (hs4 : 4 * T ≤ s)
    (hsc : c ≤ s) :
    ∫⁻ η, ENNReal.ofReal (m η * ∫ t, W (t - c * η) * G t) ≤
      ENNReal.ofReal (64 * B * μ * (T / c) * D) := by
  have hs : 0 < s := hc.trans_le hsc
  have hB : 0 ≤ B := (hW0 0).trans (hWB 0)
  have hμ : 0 ≤ μ := by
    have := (hm0 0).trans (hmμ 0)
    simp only [abs_zero, add_zero, one_pow, inv_one, mul_one] at this
    exact this
  obtain ⟨hint, hle⟩ := integral_env_le hG hG0 hs hblock
  have hD : 0 ≤ D :=
    (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hG0 t).trans (hblock 0)
  -- the inner integrals
  have hcont2 : Continuous fun p : ℝ × ℝ ↦ W (p.2 - c * p.1) * G p.2 :=
    (hW.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).mul
      (hG.comp continuous_snd)
  have hinner : ∀ η, Integrable fun t ↦ W (t - c * η) * G t := fun η ↦ by
    refine ((hW.comp (continuous_id.sub continuous_const)).mul hG).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := c * η - 2 * T) (b := c * η + 2 * T))
        fun t ht ↦ ?_)
    have h : 2 * T ≤ |t - c * η| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h' | h'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hWs _ h]
  have hI0 : ∀ η, 0 ≤ ∫ t, W (t - c * η) * G t := fun η ↦
    integral_nonneg fun t ↦ mul_nonneg (hW0 _) (hG0 t)
  -- to a double lintegral
  have e1 : ∀ η, ENNReal.ofReal (m η * ∫ t, W (t - c * η) * G t) =
      ∫⁻ t, ENNReal.ofReal (m η * W (t - c * η) * G t) := fun η ↦ by
    rw [ENNReal.ofReal_mul (hm0 η), ofReal_integral_eq_lintegral_ofReal (hinner η)
      (Eventually.of_forall fun t ↦ mul_nonneg (hW0 _) (hG0 t)), ← lintegral_const_mul']
    · congr 1; ext t
      rw [← ENNReal.ofReal_mul (hm0 η), mul_assoc]
    · exact ENNReal.ofReal_ne_top
  simp_rw [e1]
  have hmeas3 : Measurable (Function.uncurry fun η t ↦ ENNReal.ofReal (m η * W (t - c * η) * G t)) :=
    ENNReal.measurable_ofReal.comp
      (((hm.comp measurable_fst).mul (hW.comp (continuous_snd.sub
        (continuous_const.mul continuous_fst))).measurable).mul (hG.comp continuous_snd).measurable)
  rw [lintegral_lintegral_swap hmeas3.aemeasurable]
  -- the inner `η`-integral is at most `16 B μ (T/c) e(t)`
  have hρ : ∀ t, ∫⁻ η, ENNReal.ofReal (m η * W (t - c * η) * G t) ≤
      ENNReal.ofReal (16 * B * μ * (T / c) * envW s t * G t) := by
    intro t
    set S : Set ℝ := Set.Ioo ((t - 2 * T) / c) ((t + 2 * T) / c)
    have hpt : ∀ η, ENNReal.ofReal (m η * W (t - c * η) * G t) ≤
        S.indicator (fun _ ↦ ENNReal.ofReal (4 * B * μ * envW s t * G t)) η := by
      intro η
      by_cases hη : η ∈ S
      · rw [Set.indicator_of_mem hη]
        apply ENNReal.ofReal_le_ofReal
        have hlt : |t - c * η| < 2 * T := by
          obtain ⟨h1, h2⟩ := hη
          rw [div_lt_iff₀ hc] at h1
          rw [lt_div_iff₀ hc] at h2
          rw [abs_lt]; constructor <;> nlinarith
        have h1 := (hmμ η).trans (mul_le_mul_of_nonneg_left (inv_sq_le_envW hc hs4 hsc hlt) hμ)
        have h2 := hWB (t - c * η)
        have := hW0 (t - c * η)
        have := hG0 t
        have := envW_pos hs t
        calc m η * W (t - c * η) * G t ≤ (μ * (4 * envW s t)) * B * G t := by gcongr
          _ = 4 * B * μ * envW s t * G t := by ring
      · rw [Set.indicator_of_notMem hη]
        have hge : 2 * T ≤ |t - c * η| := by
          by_contra hlt
          push Not at hlt
          apply hη
          rw [abs_lt] at hlt
          constructor
          · rw [div_lt_iff₀ hc]; linarith
          · rw [lt_div_iff₀ hc]; linarith
        rw [hWs _ hge]; simp
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by have := envW_pos hs t; have := hG0 t; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e : (t + 2 * T) / c - (t - 2 * T) / c = 4 * T / c := by field_simp; ring
    rw [e]
    apply le_of_eq
    field_simp
    ring
  refine (lintegral_mono hρ).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · apply ENNReal.ofReal_le_ofReal
    have e : ∫ t, 16 * B * μ * (T / c) * envW s t * G t =
        16 * B * μ * (T / c) * ∫ t, G t * envW s t := by
      rw [← integral_const_mul]; congr 1; ext t; ring
    rw [e]
    have hK : 0 ≤ 16 * B * μ * (T / c) := by positivity
    calc 16 * B * μ * (T / c) * ∫ t, G t * envW s t ≤ 16 * B * μ * (T / c) * (4 * D) :=
          mul_le_mul_of_nonneg_left hle hK
      _ = _ := by ring
  · exact (hint.const_mul (16 * B * μ * (T / c))).congr
      (Eventually.of_forall fun t ↦ by simp only; ring)
  · exact Eventually.of_forall fun t ↦ by
      have := envW_pos hs t; have := hG0 t; positivity
