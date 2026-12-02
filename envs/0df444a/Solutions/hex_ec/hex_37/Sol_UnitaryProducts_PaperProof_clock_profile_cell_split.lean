-- Prove2me | solution 1 for UnitaryProducts.PaperProof.clock_profile_cell_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:04:32.952504+00:00
-- url     : https://prove2.me/submissions/3d398108-ef90-4490-bd4c-6ec291ee0314

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Theorems.hex_a1.hex_66.Thm_UnitaryProducts_PaperProof_clock_profile_unit_interval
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
theorem _root_.solution (T : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    IntervalIntegrable (fun t ↦ f (t - clock t)) volume 0 T ∧
    (∫ t in (0 : ℝ)..T, f (t - clock t)) =
      ∑ k ∈ Finset.range T,
        ((∫ t in (k : ℝ)..(k + 1 / 2), f (t - k)) +
         (∫ t in ((k : ℝ) + 1 / 2)..(k + 1), f (t - k - 1))) ∧
    (∫ t in (0 : ℝ)..T, f (t - clock t)) =
      (T : ℝ) * ∫ u in (-(1 / 2) : ℝ)..(1 / 2), f u := by
  have hi (k : ℕ) (_hk : k < T) :
      IntervalIntegrable (fun t ↦ f (t - clock t)) volume k ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (clock_profile_unit_interval k hf).1
  have hint := IntervalIntegrable.trans_iterate (a := fun k : ℕ ↦ (k : ℝ)) hi
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hint hsum
  refine ⟨hint, ?_, ?_⟩
  · rw [← hsum]
    exact Finset.sum_congr rfl (fun k _ ↦ (clock_profile_unit_interval k hf).2.1)
  · rw [← hsum]
    simp only [(clock_profile_unit_interval _ hf).2.2,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
end UnitaryProducts.PaperProof
