-- Prove2me | solution 1 for RGGThreshold.rbf_cpk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:00.561083+00:00
-- url     : https://prove2.me/submissions/7aab4fcd-22e8-4bbb-baae-10a4314cd0e8

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF
import Definitions.hex_0f.hex_b8.Def_RGGThreshold_sphCDF
import Theorems.hex_b3.hex_8f.Thm_RGGThreshold_rbf_cpkle

theorem solution : ∃ C : ℝ, ∀ k : ℕ, 3 ≤ k → ∀ p : ℝ, 0 < p → p < 1 / 3 → ∀ c : ℝ,
    (RGGDetect.unifSphere k).real {y | c ≤ Real.sqrt k * RGGThreshold.firstCoord y} = p →
    |c - RGGThreshold.zp p| ≤ C * (1 + Real.log (1 / p)) ^ 3 / k := by
  obtain ⟨C, hC⟩ := RGGThreshold.rbf_cpkle
  exact ⟨C, fun k hk p hp0 hp1 c hc => hC k hk p hp0 hp1.le c hc⟩
