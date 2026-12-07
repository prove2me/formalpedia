-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.physical_exponential_compensator_bounded_by_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:04:07.418227+00:00
-- url     : https://prove2.me/submissions/a923733a-ae11-44f6-9d85-83ac2c9e2c09

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (q t K : Time) (c : ℝ)
    (hK : Clock.occupation Y w t ≤ (K : Mass)) :
    ‖∫ r in Ioc (0 : ℝ) (t : ℝ), (Y r.toNNReal w).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))‖ ≤ |c| * (K : ℝ) := by
  let f (r : ℝ) : ℝ := (Y r.toNNReal w).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))
  let P := (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ))
  have hPt (r : ℝ) : ENNReal.ofReal ‖f r‖ ≤ ENNReal.ofReal |c| * Y r.toNNReal w := by
    let y := Y r.toNNReal w
    have hExp : Real.exp (-((q : ℝ)*y.toReal)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
    have hNorm : ‖f r‖ ≤ |c| * y.toReal := by
      change ‖y.toReal * (c * Real.exp (-((q : ℝ)*y.toReal)))‖ ≤ _
      simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (Real.exp_nonneg _)]
      rw [← mul_assoc,mul_comm y.toReal |c|]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) hExp
    refine (ENNReal.ofReal_le_ofReal hNorm).trans ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  have hUpper : (∫⁻ r, ENNReal.ofReal ‖f r‖ ∂P) ≤ ENNReal.ofReal (|c| * (K : ℝ)) := by
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_coe_nnreal]
    apply mul_le_mul' le_rfl
    exact (lintegral_mono_set Ioc_subset_Icc_self (f := fun z : ℝ => Y z.toNNReal w)).trans hK
  exact (norm_integral_le_lintegral_norm f).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) K.coe_nonneg)))
