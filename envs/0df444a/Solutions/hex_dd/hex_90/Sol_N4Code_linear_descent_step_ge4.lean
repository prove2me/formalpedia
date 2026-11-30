-- Prove2me | solution 1 for N4Code.linear_descent_step_ge4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:51:13.708914+00:00
-- url     : https://prove2.me/submissions/c2527123-fb3e-4d58-a9cb-9b4a12e689f8

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_fd.hex_3a.Thm_N4Code_universalStrictBetter_of_cast
import Theorems.hex_1b.hex_06.Thm_N4Code_linear_cor1
import Theorems.hex_08.hex_d6.Thm_N4Code_spread_decrease_m2
import Theorems.hex_10.hex_dc.Thm_N4Code_r2_case14_hb
import Theorems.hex_7f.hex_81.Thm_N4Code_r2_case14_par
import Theorems.hex_e6.hex_76.Thm_N4Code_linear_descent_step_m1

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n a b c : ℕ}
    (hsorted : c ≤ b ∧ b ≤ a) (hsum : a + b + c = n) (hspread : 4 ≤ a - c) :
    ∃ a' c' : ℕ, ∃ hsum' : a' + b + c' = n,
      max a' (max b c') - min a' (min b c') < a - c ∧
        UniversalStrictBetter (linCode a' b c' hsum') (linCode a b c hsum) := by
  have hcb : c ≤ b := hsorted.1
  have hba : b ≤ a := hsorted.2
  have hsum2 : (a - 2) + b + (c + 2) = n := by
    calc
      (a - 2) + b + (c + 2) = a + b + c := by omega
      _ = n := hsum
  by_cases hpar1 : SameParity a b c
  · exact linear_descent_step_m1 hsorted hsum (by omega) (Or.inl hpar1)
  · by_cases hpar2 : SameParity (a + 1) b c
    · exact linear_descent_step_m1 hsorted hsum (by omega) (Or.inr hpar2)
    · by_cases hpar3 : SameParity a (b + 1) c
      · -- case 2-3 / 3-3
        have ha : c + 3 ≤ a := by omega
        have hb1 : c - 1 ≤ b := by omega
        refine ⟨a - 2, c + 2, hsum2, ?_, ?_⟩
        · have hsp2 : 3 ≤ a - c := by omega
          exact spread_decrease_m2 hcb hba hsp2
        · have hcor := linear_cor1 a b c (by omega : 2 ≤ a)
            (Or.inl ⟨hpar3, ha, hb1⟩)
          simpa [linCode] using (universalStrictBetter_of_cast (by omega : a + b + c = n) hcor)
      · -- case 2-4 / 3-4
        have hpar4 : SameParity a b (c + 1) := r2_case14_par hpar1 hpar2 hpar3
        have ha : c + 4 ≤ a := by omega
        have hb1 : c + 1 ≤ b := r2_case14_hb hcb hpar4
        refine ⟨a - 2, c + 2, hsum2, ?_, ?_⟩
        · have hsp2 : 3 ≤ a - c := by omega
          exact spread_decrease_m2 hcb hba hsp2
        · have hcor := linear_cor1 a b c (by omega : 2 ≤ a)
            (Or.inr ⟨hpar4, ha, hb1⟩)
          simpa [linCode] using (universalStrictBetter_of_cast (by omega : a + b + c = n) hcor)
end N4Code
