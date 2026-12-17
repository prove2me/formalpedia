-- Prove2me | solution 1 for Young.Hybrid.integral_env_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:45.080188+00:00
-- url     : https://prove2.me/submissions/2481f61b-7cda-4cd7-8eb9-e81dc3d4d500

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Theorems.hex_8f.hex_d0.Thm_Young_Hybrid_integral_env_half_le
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

theorem continuous_envW {s : ℝ} (hs : 0 < s) : Continuous (envW s) := by
  unfold envW
  refine Continuous.inv₀ (by fun_prop) fun t ↦ by positivity

theorem envW_neg (s t : ℝ) : envW s (-t) = envW s t := by
  unfold envW; rw [abs_neg]















end Young.Hybrid



open Finset MeasureTheory Filter Topology
open Young
open Young.Hybrid

/-- **Averaging against the envelope**: if `G ≥ 0` is continuous and `∫_a^{a+s} G ≤ D` for all
`a`, then `G (1 + |t|/s)^{-2}` is integrable with integral `≤ 4D`. -/
theorem solution {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) {s D : ℝ}
    (hs : 0 < s) (hblock : ∀ a, ∫ t in a..a + s, G t ≤ D) :
    Integrable (fun t ↦ G t * envW s t) ∧ ∫ t, G t * envW s t ≤ 4 * D := by
  have hc : Continuous fun t ↦ G t * envW s t := hG.mul (continuous_envW hs)
  have hn : ∀ t, 0 ≤ G t * envW s t := fun t ↦ mul_nonneg (hG0 t) (envW_pos hs t).le
  -- the reflected function satisfies the same block bound
  have hblock' : ∀ a, ∫ t in a..a + s, G (-t) ≤ D := fun a ↦ by
    rw [intervalIntegral.integral_comp_neg]
    have := hblock (-(a + s))
    rwa [show -(a + s) + s = -a by ring] at this
  have hpart : ∀ n : ℕ, ∫ t in -((n : ℝ) * s)..(n : ℝ) * s, G t * envW s t ≤ 4 * D := by
    intro n
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have h1 := integral_env_half_le hG hG0 hs hblock n
    have h2 := integral_env_half_le (hG.comp continuous_neg) (fun t ↦ hG0 _) hs hblock' n
    have e : ∫ t in -((n : ℝ) * s)..0, G t * envW s t =
        ∫ t in (0 : ℝ)..n * s, G (-t) * envW s t := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := (n : ℝ) * s)
        (fun t ↦ G t * envW s t)
      simp only [neg_zero, envW_neg] at this
      exact this.symm
    rw [e]
    simp only [Function.comp_def] at h2
    linarith
  have ha : Tendsto (fun n : ℕ ↦ -((n : ℝ) * s)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ) * s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hs
  have hint : Integrable fun t ↦ G t * envW s t := by
    refine integrable_of_intervalIntegral_norm_bounded (4 * D) (fun n ↦ hc.integrableOn_Ioc) ha hb
      (Eventually.of_forall fun n ↦ ?_)
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact hpart n
  exact ⟨hint, le_of_tendsto' (intervalIntegral_tendsto_integral hint ha hb) hpart⟩
