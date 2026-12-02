-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.integral_singularKernel_compl_ball_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:21:51.421066+00:00
-- url     : https://prove2.me/submissions/483fd4e3-0a93-469a-a662-fd46396cda91

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Definitions.hex_72.hex_c6.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_MeasureAndIntegrals
section
open Metric MeasureTheory Set
namespace MathLeanVanishingHorizonBoundaryReg.Internal
private lemma integral_singularKernel_compl_ball_eq_centered {d : ℕ}
    (x : Ambient d) (r q : ℝ) :
    (∫ y in (ball x r)ᶜ, Real.rpow (dist x y) (-(d : ℝ) - q)) =
      ∫ y in (ball (0 : Ambient d) r)ᶜ, Real.rpow ‖y‖ (-(d : ℝ) - q) := by
  rw [← integral_indicator measurableSet_ball.compl,
    ← integral_indicator measurableSet_ball.compl]
  rw [← integral_add_right_eq_self
    ((ball x r)ᶜ.indicator
      (fun y : Ambient d ↦ Real.rpow (dist x y) (-(d : ℝ) - q))) x]
  apply integral_congr_ae
  filter_upwards with y
  have hmem : y + x ∈ (ball x r)ᶜ ↔ y ∈ (ball (0 : Ambient d) r)ᶜ := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hy : y ∈ (ball (0 : Ambient d) r)ᶜ
  · simp [hy, hmem.mpr hy, dist_eq_norm, norm_neg]
  · simp [hy, hmem.not.mpr hy]
private lemma integral_singularKernel_compl_ball_eq {d : ℕ}
    (params : OperatorParameters d) (r q : ℝ) (hq : 0 < q) (hr : 0 < r) :
    (∫ y in (ball (0 : Ambient d) r)ᶜ, Real.rpow ‖y‖ (-(d : ℝ) - q)) =
      (d : ℝ) * volume.real (ball (0 : Ambient d) 1) *
        (Real.rpow r (-q) / q) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp params.dimension_pos
  let f : ℝ → ℝ := fun t ↦
    (Ici r).indicator (fun t ↦ Real.rpow t (-(d : ℝ) - q)) t
  have hleft : (∫ y in (ball (0 : Ambient d) r)ᶜ,
      Real.rpow ‖y‖ (-(d : ℝ) - q)) = ∫ y : Ambient d, f ‖y‖ := by
    rw [← integral_indicator measurableSet_ball.compl]
    apply integral_congr_ae
    filter_upwards with y
    simp only [f, Set.indicator_apply]
    have hmem : y ∈ (ball (0 : Ambient d) r)ᶜ ↔ ‖y‖ ∈ Ici r := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hy : y ∈ (ball (0 : Ambient d) r)ᶜ
    · simp [hy, hmem.mp hy]
    · simp [hy, hmem.not.mp hy]
  rw [hleft, integral_fun_norm_addHaar volume f]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  have hradial : (∫ y in Ioi (0 : ℝ), y ^ (d - 1) * f y) =
      ∫ y in Ici r, Real.rpow y (-1 - q) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with y
    simp only [f, Set.indicator_apply, Set.mem_Ioi, Set.mem_Ici]
    by_cases hy0 : 0 < y <;> by_cases hyr : r ≤ y
    · simp only [hy0, hyr, ↓reduceIte]
      rw [← Real.rpow_natCast]
      rw [show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by
        have hd1 : 1 ≤ d := params.dimension_pos
        norm_cast]
      rw [Real.rpow_eq_pow, Real.rpow_eq_pow]
      rw [← Real.rpow_add hy0]
      congr 1
      ring
    · simp [hy0, hyr]
    · exfalso
      exact hy0 (hr.trans_le hyr)
    · simp [hy0, hyr]
  rw [hradial, integral_Ici_eq_integral_Ioi]
  have hint := integral_Ioi_rpow_of_lt (a := -1 - q)
    (by linarith : -1 - q < -1) hr
  change (∫ t in Ioi r, Real.rpow t (-1 - q)) = _ at hint
  rw [hint]
  rw [show -1 - q + 1 = -q by ring]
  rw [Real.rpow_eq_pow]
  field_simp
end MathLeanVanishingHorizonBoundaryReg.Internal
end

set_option autoImplicit true
open Metric MeasureTheory Set
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
namespace MathLeanVanishingHorizonBoundaryReg.Internal
theorem _root_.solution {d : ℕ} (params : OperatorParameters d)
    (q : ℝ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Ambient d, ∀ r : ℝ, 0 < r →
      ∫ y in (ball x r)ᶜ, Real.rpow (dist x y) (-(d : ℝ) - q) ≤
        C * Real.rpow r (-q) := by
  let A : ℝ := (d : ℝ) * volume.real (ball (0 : Ambient d) 1) / q
  have hA : 0 ≤ A := by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg) hq.le
  refine ⟨A + 1, by linarith, ?_⟩
  intro x r hr
  rw [integral_singularKernel_compl_ball_eq_centered,
    integral_singularKernel_compl_ball_eq params r q hq hr]
  have hpow : 0 ≤ Real.rpow r (-q) := (Real.rpow_pos_of_pos hr _).le
  calc
    (d : ℝ) * volume.real (ball (0 : Ambient d) 1) * (Real.rpow r (-q) / q) =
        A * Real.rpow r (-q) := by simp only [A]; ring
    _ ≤ (A + 1) * Real.rpow r (-q) := mul_le_mul_of_nonneg_right (by linarith) hpow
end MathLeanVanishingHorizonBoundaryReg.Internal
