-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.val_pow_sub_one_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:16:20.690785+00:00
-- url     : https://prove2.me/submissions/2624306c-6131-4d14-b09b-117809e817a2

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
import Theorems.hex_34.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_LTE_natCast_eq_zero_of_not_dvd
import Theorems.hex_d2.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_LTE_geom_nonneg
import Theorems.hex_fe.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_LTE_v_x_zero
import Theorems.hex_c7.hex_0e.Thm_Formalism_MainNotions_UnusedSlot80_LTE_geom_expand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
private theorem v_finset_sum_nonneg_of_forall {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, 0 ≤ v (f i)) : 0 ≤ v (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun y => 0 ≤ v y)
    (fun a b ha hb => le_trans (le_min ha hb) (v.map_add a b))
    (by rw [AddValuation.map_zero]; exact le_top) h
private theorem v_add_eq_left_of_v_lt {a b : K} (h : v a < v b) : v (a + b) = v a := by
  apply le_antisymm
  · have h1 := v.map_add (a + b) (-b)
    rw [AddValuation.map_neg, add_neg_cancel_right] at h1
    rcases min_le_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 h)
  · exact le_trans (le_min le_rfl h.le) (v.map_add a b)
end Formalism.MainNotions.UnusedSlot80.LTE
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hv : v (p : K) = 1) {x : K}
    (hy : 0 < v (x - 1)) {m : ℕ} (hm : ¬ p ∣ m) : v (x ^ m - 1) = v (x - 1) := by
  have hx : 0 ≤ v x := (v_x_zero v hy).ge
  have hm0 : v (m : K) = 0 := natCast_eq_zero_of_not_dvd v hp hv hm
  have hlt : v (m : K) <
      v ((x - 1) * ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, x ^ i) := by
    rw [hm0, AddValuation.map_mul]
    exact lt_of_lt_of_le hy (le_add_of_nonneg_right
      (v_finset_sum_nonneg_of_forall v _ _ (fun j _ => geom_nonneg v hx j)))
  have hS : v (∑ j ∈ Finset.range m, x ^ j) = 0 := by
    rw [geom_expand, v_add_eq_left_of_v_lt v hlt, hm0]
  rw [← geom_sum_mul x m, AddValuation.map_mul, hS, zero_add]
end Formalism.MainNotions.UnusedSlot80.LTE
