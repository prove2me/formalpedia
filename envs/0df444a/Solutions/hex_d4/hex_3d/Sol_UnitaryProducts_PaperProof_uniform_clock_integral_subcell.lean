-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_clock_integral_subcell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:52.777346+00:00
-- url     : https://prove2.me/submissions/a1e1676f-fe61-4ad3-9fd9-ab0ed1451479

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Theorems.hex_a6.hex_b7.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_error_eq_on_closed_cell
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {N : ℕ} (j : ℤ)
    {f : ℝ → ℝ} (he : ∀ t, f (-t) = f t) {a b : ℝ}
    (hab : a ≤ b) (ha : -(1 / 2 : ℝ) ≤ a) (hb : b ≤ 1 / 2) :
    (∫ s in (((j : ℝ) + a) / N)..(((j : ℝ) + b) / N), f (((N : ℝ) * s - clock (N * s)))) =
      (1 / N) * ∫ t in a..b, f t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hslope : ((j : ℝ) + a) / N ≤ ((j : ℝ) + b) / N := by gcongr
  trans ∫ s in (((j : ℝ) + a) / N)..(((j : ℝ) + b) / N), f (-(j : ℝ) + N * s)
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hslope] at hs
    have hlo := (div_le_iff₀' hn).mp hs.1
    have hhi := (le_div_iff₀' hn).mp hs.2
    have hdist : |(N : ℝ) * s - j| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hclock : |((N : ℝ) * s - clock (N * s))| = |(N : ℝ) * s - j| := by
      simpa only [abs_sub_comm] using clock_error_eq_on_closed_cell j hdist
    simp only [neg_add_eq_sub]
    rcases abs_eq_abs.mp hclock with h | h <;> rw [h]
    exact he _
  · simpa only [mul_div_cancel₀ _ hn.ne', neg_add_cancel_left, smul_eq_mul, one_div] using
      intervalIntegral.integral_comp_add_mul
        (a := ((j : ℝ) + a) / N) (b := ((j : ℝ) + b) / N) f hn.ne' (-(j : ℝ))
end UnitaryProducts.PaperProof
