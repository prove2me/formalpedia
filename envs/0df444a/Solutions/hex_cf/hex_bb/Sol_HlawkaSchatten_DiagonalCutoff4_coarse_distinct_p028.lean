-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T02:19:38.467989+00:00
-- url     : https://prove2.me/submissions/6c4ebecd-9737-466c-ae55-be8b5569161e

import Theorems.hex_3c.hex_2a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b000
import Theorems.hex_e3.hex_2c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b001
import Theorems.hex_02.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b002
import Theorems.hex_99.hex_ec.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b003
import Theorems.hex_ba.hex_f3.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b004
import Theorems.hex_e8.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b005
import Theorems.hex_62.hex_e5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b006
import Theorems.hex_4a.hex_0f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b007
import Theorems.hex_dd.hex_ac.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b008
import Theorems.hex_46.hex_06.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b009
import Theorems.hex_c2.hex_d8.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b010
import Theorems.hex_bb.hex_d6.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b011
import Theorems.hex_dc.hex_46.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b012
import Theorems.hex_6e.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b013
import Theorems.hex_6e.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b014
import Theorems.hex_9e.hex_b4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b015
import Theorems.hex_02.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b016
import Theorems.hex_6b.hex_40.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b017
import Theorems.hex_87.hex_e9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b018
import Theorems.hex_eb.hex_2c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b019
import Theorems.hex_52.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b020
import Theorems.hex_1f.hex_a4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b021
import Theorems.hex_16.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b022
import Theorems.hex_b8.hex_e2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b023
import Theorems.hex_67.hex_48.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b024
import Theorems.hex_fa.hex_e1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b025
import Theorems.hex_b4.hex_8b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b026
import Theorems.hex_c0.hex_da.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b027
import Theorems.hex_57.hex_89.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b028
import Theorems.hex_88.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b029
import Theorems.hex_99.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b030
import Theorems.hex_62.hex_d7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b031
import Theorems.hex_78.hex_93.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b032
import Theorems.hex_b7.hex_e4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b033
import Theorems.hex_f2.hex_22.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b034
import Theorems.hex_26.hex_62.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b035
import Theorems.hex_18.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b036
import Theorems.hex_56.hex_ed.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b037
import Theorems.hex_7a.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b038
import Theorems.hex_3a.hex_36.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b039
import Theorems.hex_a6.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b040
import Theorems.hex_9a.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_b041
import Theorems.hex_14.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_positive63
import Theorems.hex_5d.hex_d6.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p028_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p028 (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact coarse_distinct_p028_b000 p hpa hpb c (by omega) hb0 hn63 hn87 X hX
    by_cases hb1 : c.val < 6
    · exact coarse_distinct_p028_b001 p hpa hpb c (by omega) hb1 hn63 hn87 X hX
    by_cases hb2 : c.val < 9
    · exact coarse_distinct_p028_b002 p hpa hpb c (by omega) hb2 hn63 hn87 X hX
    by_cases hb3 : c.val < 12
    · exact coarse_distinct_p028_b003 p hpa hpb c (by omega) hb3 hn63 hn87 X hX
    by_cases hb4 : c.val < 14
    · exact coarse_distinct_p028_b004 p hpa hpb c (by omega) hb4 hn63 hn87 X hX
    by_cases hb5 : c.val < 16
    · exact coarse_distinct_p028_b005 p hpa hpb c (by omega) hb5 hn63 hn87 X hX
    by_cases hb6 : c.val < 18
    · exact coarse_distinct_p028_b006 p hpa hpb c (by omega) hb6 hn63 hn87 X hX
    by_cases hb7 : c.val < 20
    · exact coarse_distinct_p028_b007 p hpa hpb c (by omega) hb7 hn63 hn87 X hX
    by_cases hb8 : c.val < 22
    · exact coarse_distinct_p028_b008 p hpa hpb c (by omega) hb8 hn63 hn87 X hX
    by_cases hb9 : c.val < 24
    · exact coarse_distinct_p028_b009 p hpa hpb c (by omega) hb9 hn63 hn87 X hX
    by_cases hb10 : c.val < 27
    · exact coarse_distinct_p028_b010 p hpa hpb c (by omega) hb10 hn63 hn87 X hX
    by_cases hb11 : c.val < 29
    · exact coarse_distinct_p028_b011 p hpa hpb c (by omega) hb11 hn63 hn87 X hX
    by_cases hb12 : c.val < 31
    · exact coarse_distinct_p028_b012 p hpa hpb c (by omega) hb12 hn63 hn87 X hX
    by_cases hb13 : c.val < 33
    · exact coarse_distinct_p028_b013 p hpa hpb c (by omega) hb13 hn63 hn87 X hX
    by_cases hb14 : c.val < 36
    · exact coarse_distinct_p028_b014 p hpa hpb c (by omega) hb14 hn63 hn87 X hX
    by_cases hb15 : c.val < 38
    · exact coarse_distinct_p028_b015 p hpa hpb c (by omega) hb15 hn63 hn87 X hX
    by_cases hb16 : c.val < 40
    · exact coarse_distinct_p028_b016 p hpa hpb c (by omega) hb16 hn63 hn87 X hX
    by_cases hb17 : c.val < 43
    · exact coarse_distinct_p028_b017 p hpa hpb c (by omega) hb17 hn63 hn87 X hX
    by_cases hb18 : c.val < 45
    · exact coarse_distinct_p028_b018 p hpa hpb c (by omega) hb18 hn63 hn87 X hX
    by_cases hb19 : c.val < 47
    · exact coarse_distinct_p028_b019 p hpa hpb c (by omega) hb19 hn63 hn87 X hX
    by_cases hb20 : c.val < 48
    · exact coarse_distinct_p028_b020 p hpa hpb c (by omega) hb20 hn63 hn87 X hX
    by_cases hb21 : c.val < 49
    · exact coarse_distinct_p028_b021 p hpa hpb c (by omega) hb21 hn63 hn87 X hX
    by_cases hb22 : c.val < 50
    · exact coarse_distinct_p028_b022 p hpa hpb c (by omega) hb22 hn63 hn87 X hX
    by_cases hb23 : c.val < 51
    · exact coarse_distinct_p028_b023 p hpa hpb c (by omega) hb23 hn63 hn87 X hX
    by_cases hb24 : c.val < 52
    · exact coarse_distinct_p028_b024 p hpa hpb c (by omega) hb24 hn63 hn87 X hX
    by_cases hb25 : c.val < 56
    · exact coarse_distinct_p028_b025 p hpa hpb c (by omega) hb25 hn63 hn87 X hX
    by_cases hb26 : c.val < 57
    · exact coarse_distinct_p028_b026 p hpa hpb c (by omega) hb26 hn63 hn87 X hX
    by_cases hb27 : c.val < 58
    · exact coarse_distinct_p028_b027 p hpa hpb c (by omega) hb27 hn63 hn87 X hX
    by_cases hb28 : c.val < 59
    · exact coarse_distinct_p028_b028 p hpa hpb c (by omega) hb28 hn63 hn87 X hX
    by_cases hb29 : c.val < 60
    · exact coarse_distinct_p028_b029 p hpa hpb c (by omega) hb29 hn63 hn87 X hX
    by_cases hb30 : c.val < 65
    · exact coarse_distinct_p028_b030 p hpa hpb c (by omega) hb30 hn63 hn87 X hX
    by_cases hb31 : c.val < 68
    · exact coarse_distinct_p028_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 70
    · exact coarse_distinct_p028_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 72
    · exact coarse_distinct_p028_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 75
    · exact coarse_distinct_p028_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 76
    · exact coarse_distinct_p028_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    by_cases hb36 : c.val < 78
    · exact coarse_distinct_p028_b036 p hpa hpb c (by omega) hb36 hn63 hn87 X hX
    by_cases hb37 : c.val < 80
    · exact coarse_distinct_p028_b037 p hpa hpb c (by omega) hb37 hn63 hn87 X hX
    by_cases hb38 : c.val < 82
    · exact coarse_distinct_p028_b038 p hpa hpb c (by omega) hb38 hn63 hn87 X hX
    by_cases hb39 : c.val < 83
    · exact coarse_distinct_p028_b039 p hpa hpb c (by omega) hb39 hn63 hn87 X hX
    by_cases hb40 : c.val < 85
    · exact coarse_distinct_p028_b040 p hpa hpb c (by omega) hb40 hn63 hn87 X hX
    exact coarse_distinct_p028_b041 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p028_positive63 p hpa hpb
    · exact coarse_distinct_p028_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) hex,
    positive_chart_ratio_of_cases p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (91/16 : ℝ) ≤ p) (hpb : p ≤ (93/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (8679/4000 : ℝ) (80697/50000 : ℝ) (82433/100000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p028 p hpa hpb

#print axioms solution
