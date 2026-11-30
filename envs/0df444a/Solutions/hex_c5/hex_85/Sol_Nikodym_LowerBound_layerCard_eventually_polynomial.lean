-- Prove2me | solution 1 for Nikodym.LowerBound.layerCard_eventually_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:50:00.909393+00:00
-- url     : https://prove2.me/submissions/d753b8d1-93c3-48c1-9a55-23ec8e98ba70

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_29.hex_8a.Thm_Nikodym_LowerBound_EventuallyPoly_congr
import Theorems.hex_97.hex_ee.Thm_Nikodym_LowerBound_EventuallyPoly_add
import Theorems.hex_2a.hex_4c.Thm_Nikodym_LowerBound_EventuallyPoly_sum
import Theorems.hex_65.hex_3d.Thm_Nikodym_LowerBound_EventuallyPoly_shift
import Theorems.hex_6f.hex_d6.Thm_Nikodym_LowerBound_EventuallyPoly_partialSum
import Theorems.hex_78.hex_80.Thm_Nikodym_LowerBound_slice_downClosed
import Theorems.hex_31.hex_bc.Thm_Nikodym_LowerBound_layerCard_eq_sum_slice
import Theorems.hex_f2.hex_f1.Thm_Nikodym_LowerBound_exists_slice_stable
import Theorems.hex_dc.hex_43.Thm_Nikodym_LowerBound_mem_layer


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {N : ℕ} (S : Set (Fin N → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin N → ℕ, (∀ i, β i ≤ α i) → β ∈ S) :
    EventuallyPoly (fun t ↦ (layerCard S t : ℚ)) := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [eval_zero, Nat.cast_eq_zero, layerCard, card_eq_zero, eq_empty_iff_forall_notMem]
    intro β hβ
    have h := (mem_layer.mp hβ).1
    rw [Fin.sum_univ_zero] at h
    omega
  | succ N ih =>
    obtain ⟨J, hJ⟩ := exists_slice_stable hS
    have hsl : ∀ j, EventuallyPoly (fun t ↦ (layerCard (slice S j) t : ℚ)) := fun j ↦
      ih _ (slice_downClosed hS j)
    have key : EventuallyPoly (fun t ↦ ∑ j ∈ range J, (layerCard (slice S j) (t - j) : ℚ) +
        ∑ u ∈ range (t - J + 1), (layerCard (slice S J) u : ℚ)) :=
      (EventuallyPoly.sum (range J) fun j _ ↦ (hsl j).shift j).add ((hsl J).partialSum.shift J)
    refine key.congr ?_
    filter_upwards [eventually_ge_atTop J] with t ht
    rw [layerCard_eq_sum_slice, Nat.cast_sum,
      ← sum_range_add_sum_Ico _ (by omega : J ≤ t + 1)]
    congr 1
    have hst : ∑ j ∈ Ico J (t + 1), (layerCard (slice S j) (t - j) : ℚ) =
        ∑ j ∈ Ico J (t + 1), (layerCard (slice S J) (t - j) : ℚ) :=
      sum_congr rfl fun j hj ↦ by rw [hJ j (mem_Ico.mp hj).1]
    rw [hst, sum_Ico_eq_sum_range, show t + 1 - J = t - J + 1 by omega]
    refine (sum_range_reflect (fun u ↦ (layerCard (slice S J) u : ℚ)) (t - J + 1)).symm.trans
      (sum_congr rfl fun k hk ↦ ?_)
    have hk := mem_range.mp hk
    rw [show t - J + 1 - 1 - k = t - (J + k) by omega]
end Nikodym.LowerBound
