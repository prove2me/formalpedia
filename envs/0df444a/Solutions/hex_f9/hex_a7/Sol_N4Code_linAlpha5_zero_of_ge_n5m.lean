-- Prove2me | solution 1 for N4Code.linAlpha5_zero_of_ge_n5m
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:39.784258+00:00
-- url     : https://prove2.me/submissions/b18100ce-8908-494e-9e13-e568a255279e

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_9b.hex_fe.Thm_P2M_N4Code_linY5_false_iff__b36804431ac5
import Theorems.hex_b6.hex_ff.Thm_N4Code_linAlpha5_eq_two_mul
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hn56 : n5 ≤ n6) (_hn53 : n5 ≤ n3) (hd : n5 + m ≤ d) :
    linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d = 0 := by
  rw [linAlpha5_eq_two_mul d hn3]
  have hcol : linearCode n3 n5 n6 ⟨0, by omega⟩ = col3 := by
    simp [linearCode, hn3]
  have hge : m ≤ d := by omega
  have hempty : (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧ dCode (linearCode n3 n5 n6) y = d ∧
        y ⟨0, by omega⟩ = false) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hY, hdC, hyt⟩
    have hw := (linY5_false_iff' y hn3 hpar hm hyt hdC hge hn56).1 hY
    have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 := by
      simpa [linear_count_5] using (w_i_le_count (linearCode n3 n5 n6) 5 y)
    have hd5 : d - m ≤ n5 := by omega
    have hdeq : d = n5 + m := by omega
    have hw3ge : w_i (linearCode n3 n5 n6) 3 y ≥ n5 + m + 1 - k := by omega
    have hw3le : 2 * w_i (linearCode n3 n5 n6) 3 y ≤ n3 + n5 - 2 := by omega
    omega
  simp [hempty]
end N4Code
