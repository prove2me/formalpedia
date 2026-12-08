-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.tiltedStrictMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:10:49.427207+00:00
-- url     : https://prove2.me/submissions/e987d7ad-6fee-4151-a41d-29a393d93e56

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 ≤ b)
    (hMono : MonotoneOn W (Ici 0))
    (hgt : ∃ c ≥ b, W b < W c)
    (hi : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (b+y)) (Ioi 0)) :
    W b < θ * ∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (b+y) := by
  let f (y : ℝ) := Real.exp (-θ*y)*W (b+y)
  let e (y : ℝ) := Real.exp (-θ*y)
  have he : IntegrableOn e (Ioi 0) := integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0
  set F := fun y => f y - e y * W b
  have hF : IntegrableOn F (Ioi 0) := hi.sub (he.mul_const (W b))
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F := by
    change ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ F y
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun y hy => ?_)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (hMono hb (by simp; linarith [show 0 < y from hy]) (by linarith [show 0 < y from hy]))
      (Real.exp_nonneg _))
  obtain ⟨c,hc,hc'⟩ := hgt
  have hPos : 0 < ∫ y in Ioi (0:ℝ), F y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hNonneg hF]
    have hset : Ioi (max 0 (c-b)) ⊆ Function.support F ∩ Ioi 0 := by
      intro y hy
      have hy0 : 0 < y := lt_of_le_of_lt (le_max_left 0 _) hy
      have hyc : c ≤ b+y := by linarith [lt_of_le_of_lt (le_max_right 0 (c-b)) hy]
      have hW : W b < W (b+y) := hc'.trans_le (hMono (hb.trans hc) (hb.trans (by linarith)) hyc)
      exact ⟨(sub_pos.mpr (mul_lt_mul_of_pos_left hW (Real.exp_pos _))).ne',hy0⟩
    exact lt_of_lt_of_le (by simp : 0 < volume (Ioi (max 0 (c-b)))) (measure_mono hset)
  have hNorm : ∫ y in Ioi (0:ℝ), e y = θ⁻¹ := by
    simpa [e,div_eq_mul_inv] using (integral_exp_mul_Ioi (neg_neg_of_pos hθ) 0)
  rw [show (∫ y in Ioi (0:ℝ), F y) =
      (∫ y in Ioi (0:ℝ), f y)-(∫ y in Ioi (0:ℝ), e y * W b) from
    integral_sub hi (he.mul_const (W b)),integral_mul_const,hNorm,sub_pos] at hPos
  change W b < θ * ∫ y in Ioi (0:ℝ), f y
  have HH := mul_lt_mul_of_pos_left hPos hθ
  rwa [← mul_assoc,mul_inv_cancel₀ hθ.ne',one_mul] at HH
