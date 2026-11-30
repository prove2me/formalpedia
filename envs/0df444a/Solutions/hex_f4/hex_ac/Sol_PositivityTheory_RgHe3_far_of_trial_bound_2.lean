-- Prove2me | solution 2 for PositivityTheory.RgHe3.far_of_trial_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T15:48:13.716526+00:00
-- url     : https://prove2.me/submissions/7a5bcde3-642a-4d4b-b1f0-42d408574c0f

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_32.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_FarWeightBounds_LargeParameterSqrtBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe

theorem solution : Trial → Core → Far := by
--EXTRA--
  intro hT hC n ε ε' e lam d d' g hfit hov hd'
  obtain ⟨C, hC0, hTr⟩ := hT n ε ε' e lam d d' g hfit hov
  set J : ℕ := ⌈C⌉₊ + 1 with hJ
  have hJC : C + 1 ≤ (J : ℝ) := by
    rw [hJ]; push_cast; linarith [Nat.le_ceil C]
  set K := Real.sqrt (2 * C) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  set s0 : ℝ := 4 * J * K + J * (4 * J + 2 * n + 2) + 1 with hs0
  set s1 : ℝ := (n : ℝ) ^ 3 + 4 * n + 2 + 2 * J + 2 * K + 1 with hs1
  have hs0p : 1 ≤ s0 := by
    have : (0 : ℝ) ≤ 4 * J * K + J * (4 * J + 2 * n + 2) := by positivity
    rw [hs0]; linarith
  have hs1p : 1 ≤ s1 := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ 3 + 4 * n + 2 + 2 * J + 2 * K := by positivity
    rw [hs1]; linarith
  refine ⟨K + J + n, (max s0 s1) ^ 2, fun t ht hHC hgap H _ _ _ π hDS => ?_⟩
  set s := Real.sqrt t with hsdef
  have hm1 : 1 ≤ max s0 s1 := le_trans hs0p (le_max_left _ _)
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hst : s * s = t := Real.mul_self_sqrt ht0
  have hsm : max s0 s1 ≤ s := by
    rw [hsdef]; exact Real.le_sqrt_of_sq_le ht
  have hs0' : s0 ≤ s := le_trans (le_max_left _ _) hsm
  have hs1' : s1 ≤ s := le_trans (le_max_right _ _) hsm
  have hs1'' : 1 ≤ s := le_trans hs0p hs0'
  have ht1 : 1 ≤ t := by nlinarith
  obtain ⟨hU, hDense, x, hx0, hxK, hqf⟩ := hTr t ht1 hHC hgap H π hDS
  have hsq : Real.sqrt (2 * (C * t)) = K * s := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have key := hC n ε' H (res e π) hU hDense (t • d') (C * t) t J x (by positivity) hx0 hxK hqf
    (by
      intro a b hab
      have := mul_le_mul_of_nonneg_left (hd' a b hab) ht0
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith)
    (by
      rw [hsq, ← hst]
      have hP : (0 : ℝ) ≤ J * (4 * J + 2 * n + 2) := by positivity
      have hJK : (0 : ℝ) ≤ 4 * J * K := by positivity
      have h1 : s * s ≤ ((J : ℝ) - C) * (s * s) := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (J : ℝ) - C) (mul_self_nonneg s)
        linarith
      have h2 : s * (s + 1) ≤ s * (2 * s - 4 * J * K) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : s ≤ s * (s + 1) := by nlinarith
      nlinarith)
    (by
      rw [hsq, ← hst]
      nlinarith [mul_nonneg (sub_nonneg.2 hs1') (by linarith : (0 : ℝ) ≤ s), mul_nonneg hK0 hJ0,
        mul_nonneg hn0 hn0, pow_nonneg hn0 3])
  obtain ⟨mu, hmu, hclose, hj⟩ := key
  refine ⟨mu, hmu, fun a => ?_, fun H' _ _ _ σ hσ => ?_⟩
  · have h1 := hclose a
    rw [hsq] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    nlinarith [mul_nonneg hJ0 (sub_nonneg.2 hs1''), mul_nonneg hn0 (sub_nonneg.2 hs1'')]
  · obtain ⟨j, hj0, hji⟩ := hj H' σ hσ
    exact ⟨j, hj0, fun h y => hji (um h) h.2 y⟩

