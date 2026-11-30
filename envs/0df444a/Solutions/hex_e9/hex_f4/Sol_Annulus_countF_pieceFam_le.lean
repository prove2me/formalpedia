-- Prove2me | solution 1 for Annulus.countF_pieceFam_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:31.407845+00:00
-- url     : https://prove2.me/submissions/b7f68862-2eb5-436e-a0d8-c173db98a3a8

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_57.hex_f6.Thm_Annulus_piece_subset_enlarged
public import Theorems.hex_01.hex_5a.Thm_Annulus_piece_unique
public import Theorems.hex_85.hex_8a.Thm_Annulus_countF_eq_sum


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw : 0 < w) {x : Plane}
    (hx : ∀ i, ∀ j : ℕ, inner ℝ x (P i).n ≠ (P i).mid - nPieces (P i) w * w / 2 + j * w) :
    (countF (pieceFam P hw) x : ℝ≥0∞) ≤
      countF P x + ∑ i, (enlarged (P i) w \ (P i).carrier).indicator 1 x := by
  rw [countF_eq_sum, countF_eq_sum, ← Finset.sum_add_distrib]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  -- at most one piece of `P i` contains `x`
  have hle1 : ∑ j : Fin (nPieces (P i) w), (pieceFam P hw ⟨i, j⟩).carrier.indicator
      (1 : Plane → ℝ≥0∞) x ≤ 1 := by
    classical
    rw [Finset.sum_indicator_eq_sum_filter]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter fun j : Fin (nPieces (P i) w) =>
        x ∈ (pieceFam P hw ⟨i, j⟩).carrier).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (piece_unique (P i) hw (hx i) ha hb)
    exact_mod_cast this
  by_cases hxe : x ∈ enlarged (P i) w
  · by_cases hxi : x ∈ (P i).carrier
    · rw [Set.indicator_of_mem hxi, Pi.one_apply]
      exact hle1.trans le_self_add
    · have hmem : x ∈ enlarged (P i) w \ (P i).carrier := ⟨hxe, hxi⟩
      rw [Set.indicator_of_notMem hxi, Set.indicator_of_mem hmem, zero_add, Pi.one_apply]
      exact hle1
  · have h0 : ∀ j : Fin (nPieces (P i) w), (pieceFam P hw ⟨i, j⟩).carrier.indicator
        (1 : Plane → ℝ≥0∞) x = 0 := fun j =>
      Set.indicator_of_notMem (fun h => hxe (piece_subset_enlarged _ hw j.2 h)) _
    simp only [h0, Finset.sum_const_zero]
    exact zero_le
end Annulus
