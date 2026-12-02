-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniform_clock_integral_full
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:40.449162+00:00
-- url     : https://prove2.me/submissions/7e85134f-f98b-4e47-b703-b91b4584a2f1

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Theorems.hex_d4.hex_3d.Thm_UnitaryProducts_PaperProof_uniform_clock_integral_subcell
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
theorem _root_.solution {N : ℕ} (hN : 1 ≤ N) (j : ℤ)
    {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ t, f (-t) = f t) :
    (∫ s in (((j : ℝ) - 1 / 2) / N)..(((j : ℝ) + 1 / 2) / N), f (((N : ℝ) * s - clock (N * s)))) =
      (1 / N) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t) ∧
    (∫ s in (((j : ℝ) - 1 / 2) / N)..((j : ℝ) / N), f (((N : ℝ) * s - clock (N * s)))) =
      (1 / N) * (∫ t in (-(1 / 2) : ℝ)..0, f t) ∧
    (∫ s in ((j : ℝ) / N)..(((j : ℝ) + 1 / 2) / N), f (((N : ℝ) * s - clock (N * s)))) =
      (1 / N) * (∫ t in (0 : ℝ)..(1 / 2), f t) ∧
    (∫ t in (-(1 / 2) : ℝ)..0, f t) = (∫ t in (0 : ℝ)..(1 / 2), f t) ∧
    ((N - 1 : ℕ) : ℝ) * ((1 / N) * (∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t)) +
      (1 / N) * (∫ t in (-(1 / 2) : ℝ)..0, f t) +
      (1 / N) * (∫ t in (0 : ℝ)..(1 / 2), f t) =
        (∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t) := by
  have hcell (a b : ℝ) := uniform_clock_integral_subcell (N := N) j he (a := a) (b := b)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_eq_add_neg] using
      hcell (-(1 / 2)) (1 / 2) (by norm_num) le_rfl le_rfl
  · simpa only [sub_eq_add_neg, add_zero] using
      hcell (-(1 / 2)) 0 (by norm_num) le_rfl (by norm_num)
  · simpa only [add_zero] using hcell 0 (1 / 2) (by norm_num) (by norm_num) le_rfl
  · simpa only [he, neg_zero] using
      (intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1 / 2)).symm
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-(1 / 2)) 0) (hc.intervalIntegrable 0 (1 / 2))
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hN, Nat.cast_one, ← hsplit]
    field_simp
    ring
end UnitaryProducts.PaperProof
