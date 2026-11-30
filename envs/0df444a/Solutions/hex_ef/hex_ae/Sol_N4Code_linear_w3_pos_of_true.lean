-- Prove2me | solution 1 for N4Code.linear_w3_pos_of_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:25.324694+00:00
-- url     : https://prove2.me/submissions/13848108-60a3-4f57-b797-741a60cb2ee2

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (hcol : linearCode n3 n5 n6 t = col3) (ht : y t = true) :
    1 ≤ w_i (linearCode n3 n5 n6) 3 y := by
  rw [w_i_eq_card_onesOn]
  unfold onesOn
  have hmem : t ∈ (fiber (linearCode n3 n5 n6) 3).filter (fun u => y u = true) := by
    simp [fiber, hcol, colVal_col3, ht]
  have hpos : 0 < ((fiber (linearCode n3 n5 n6) 3).filter (fun u => y u = true)).card :=
    Finset.card_pos.mpr ⟨t, hmem⟩
  omega
end N4Code
