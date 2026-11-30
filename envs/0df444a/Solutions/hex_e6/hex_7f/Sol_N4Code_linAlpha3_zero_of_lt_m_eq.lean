-- Prove2me | solution 1 for N4Code.linAlpha3_zero_of_lt_m_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:44.143968+00:00
-- url     : https://prove2.me/submissions/0b7e3e27-bfca-4025-9d63-f78ff7f185b9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_ef.hex_ae.Thm_N4Code_linear_w3_pos_of_true
import Theorems.hex_60.hex_12.Thm_N4Code_linY3_true_weights
import Theorems.hex_bf.hex_43.Thm_N4Code_linAlpha3_eq_two_mul

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hd : d + 1 ≤ m) (hkm : k = m) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) = 0 := by
  rw [linAlpha3_eq_two_mul (d + 1) hn3]
  have hcol : linearCode n3 n5 n6 ⟨0, by omega⟩ = col3 := by
    simp [linearCode, hn3]
  have hkdiv : (n5 + n6) / 2 = k := by
    rw [hk, Nat.mul_div_right k (by decide : 0 < 2)]
  have hempty : (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧ dCode (linearCode n3 n5 n6) y = d + 1 ∧
        y ⟨0, by omega⟩ = true) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hY, hdC, hyt⟩
    have hw := linY3_true_weights y ⟨0, by omega⟩ hcol hyt hpar hY hdC
    have hw3 : w_i (linearCode n3 n5 n6) 3 y = d + 1 - k := by
      simpa [hkdiv] using hw.1
    have hw3pos : 1 ≤ w_i (linearCode n3 n5 n6) 3 y :=
      linear_w3_pos_of_true y ⟨0, by omega⟩ hcol hyt
    rw [hkm] at hw3
    omega
  simp [hempty]
end N4Code
