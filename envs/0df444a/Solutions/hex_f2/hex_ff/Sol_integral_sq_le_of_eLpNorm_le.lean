-- Prove2me | solution 1 for integral_sq_le_of_eLpNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:18.601288+00:00
-- url     : https://prove2.me/submissions/9c9b825f-152a-43ef-a326-2b5de5754ab3

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {h : ℂ → ℝ} (hh : MemLp h 2 (volume.restrict (ball (0 : ℂ) 1))) {ε : ℝ} (hε : 0 ≤ ε)
    (H : eLpNorm h 2 (volume.restrict (ball (0 : ℂ) 1)) ≤ ENNReal.ofReal ε) : ∫ x in ball (0 : ℂ) 1, h x ^ 2 ≤ ε ^ 2 := by
  rw [hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hε] at H
  have e : (fun x => ‖h x‖ ^ (2 : ENNReal).toReal) = fun x => h x ^ 2 := by
    funext x; simp [Real.norm_eq_abs, sq_abs]
  rw [e] at H
  have hI : 0 ≤ ∫ x in ball (0 : ℂ) 1, h x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h2 : ((2 : ENNReal).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [h2, ← Real.sqrt_eq_rpow] at H
  calc ∫ x in ball (0 : ℂ) 1, h x ^ 2 = (√(∫ x in ball (0 : ℂ) 1, h x ^ 2)) ^ 2 :=
        (Real.sq_sqrt hI).symm
    _ ≤ ε ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
