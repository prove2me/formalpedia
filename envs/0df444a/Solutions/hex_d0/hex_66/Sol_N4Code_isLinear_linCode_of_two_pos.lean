-- Prove2me | solution 1 for N4Code.isLinear_linCode_of_two_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:25.350515+00:00
-- url     : https://prove2.me/submissions/338e9697-314c-4bc3-9c80-969512cdb525

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply
import Theorems.hex_cd.hex_32.Thm_N4Code_count_linCode_3
import Theorems.hex_30.hex_f1.Thm_N4Code_count_linCode_5
import Theorems.hex_33.hex_51.Thm_N4Code_count_linCode_6
import Theorems.hex_fd.hex_f0.Thm_N4Code_linear_col_type


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n a b c : ℕ} (hsum : a + b + c = n)
    (hpos : (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c)) :
    IsLinear (linCode a b c hsum) := by
  constructor
  · intro t
    have hmem := linear_col_type (n3 := a) (n5 := b) (n6 := c)
      (Fin.cast hsum.symm t)
    -- linCode a b c hsum t = linearCode a b c (cast t)
    have hc : linCode a b c hsum t = linearCode a b c (Fin.cast hsum.symm t) := by
      unfold linCode
      rw [cast_code_apply hsum]
    rcases hmem with h3 | h5 | h6
    · right; left; rw [hc, h3]
    · right; right; left; rw [hc, h5]
    · right; right; right; rw [hc, h6]
  · rcases hpos with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
    · left; constructor
      · simpa [count_linCode_3 hsum] using ha
      · simpa [count_linCode_5 hsum] using hb
    · right; left; constructor
      · simpa [count_linCode_3 hsum] using ha
      · simpa [count_linCode_6 hsum] using hc
    · right; right; constructor
      · simpa [count_linCode_5 hsum] using hb
      · simpa [count_linCode_6 hsum] using hc
end N4Code
