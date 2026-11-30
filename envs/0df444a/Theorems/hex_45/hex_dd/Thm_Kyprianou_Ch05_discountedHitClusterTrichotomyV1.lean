-- Prove2me | Theorems.hex_45.hex_dd.Thm_Kyprianou_Ch05_discountedHitClusterTrichotomyV1
-- name    : Kyprianou.Ch05.discountedHitClusterTrichotomyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:34:45.038473+00:00
-- url     : https://prove2.me/theorems/45dd3d90-b012-541e-b617-b242a072ea22
-- title:
--   Discounted hitting cluster classification from regular and irregular tail estimates
-- statement:
--   Extract a subsequence with convergent reflected h-values. If the reflected tail is regular, the original limit equals h(0). Otherwise the original tail must be regular; its reflected limit equals positive h(0), and the irregular-tail estimate applied to the reflected sequence forces the original limit to be one.
-- source:
--   Bretagnolle (1971), Theorem 2, positive h(0) case

import Mathlib
open Filter Set Function Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitClusterTrichotomyV1
    (h : ℝ → ℝ) (hb : ∀ x, h x ∈ Icc (0 : ℝ) 1) (h0 : 0 < h 0)
    (R : (ℕ → ℝ) → Prop)
    (hreg : ∀ y : ℕ → ℝ, (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      R y → ∀ b : ℝ, Tendsto (fun n => h (-y n)) atTop (nhds b) → b = h 0)
    (hirreg : ∀ y : ℕ → ℝ, (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      ¬ R y → ∀ b c : ℝ, 0 < c →
      Tendsto (fun n => h (y n)) atTop (nhds c) →
      Tendsto (fun n => h (-y n)) atTop (nhds b) →
      b = 1 ∧ R (fun n => -y n)) :
    ∀ (y : ℕ → ℝ) (c : ℝ), (∀ n, y n ≠ 0) → Tendsto y atTop (nhds 0) →
      Tendsto (h ∘ y) atTop (nhds c) → c = 0 ∨ c = h 0 ∨ c = 1 := by sorry
