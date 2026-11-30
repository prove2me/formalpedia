-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p025
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T02:01:29.246029+00:00
-- url     : https://prove2.me/submissions/f49d13d1-9fdd-4a9b-8b24-2d44d7b49a2a

import Theorems.hex_4a.hex_ec.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b000
import Theorems.hex_78.hex_58.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b001
import Theorems.hex_49.hex_a4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b002
import Theorems.hex_34.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b003
import Theorems.hex_09.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b004
import Theorems.hex_c8.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b005
import Theorems.hex_d7.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b006
import Theorems.hex_8b.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b007
import Theorems.hex_01.hex_f5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b008
import Theorems.hex_20.hex_8d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b009
import Theorems.hex_98.hex_86.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b010
import Theorems.hex_95.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b011
import Theorems.hex_38.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b012
import Theorems.hex_c8.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b013
import Theorems.hex_bd.hex_7b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b014
import Theorems.hex_aa.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b015
import Theorems.hex_df.hex_9c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b016
import Theorems.hex_14.hex_1d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b017
import Theorems.hex_2e.hex_59.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b018
import Theorems.hex_d2.hex_5e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b019
import Theorems.hex_15.hex_40.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b020
import Theorems.hex_ae.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b021
import Theorems.hex_cd.hex_ab.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b022
import Theorems.hex_f4.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b023
import Theorems.hex_47.hex_0c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b024
import Theorems.hex_59.hex_49.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b025
import Theorems.hex_12.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b026
import Theorems.hex_cd.hex_ce.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b027
import Theorems.hex_b9.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b028
import Theorems.hex_4b.hex_0c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b029
import Theorems.hex_62.hex_1d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b030
import Theorems.hex_6f.hex_a6.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b031
import Theorems.hex_4c.hex_5e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b032
import Theorems.hex_af.hex_fd.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b033
import Theorems.hex_94.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b034
import Theorems.hex_ad.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b035
import Theorems.hex_a2.hex_5b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b036
import Theorems.hex_7a.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b037
import Theorems.hex_25.hex_17.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b038
import Theorems.hex_70.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b039
import Theorems.hex_0f.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b040
import Theorems.hex_15.hex_2e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b041
import Theorems.hex_3e.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b042
import Theorems.hex_a4.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_b043
import Theorems.hex_b4.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_positive63
import Theorems.hex_39.hex_d5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p025_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p025 (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact coarse_distinct_p025_b000 p hpa hpb c (by omega) hb0 hn63 hn87 X hX
    by_cases hb1 : c.val < 6
    · exact coarse_distinct_p025_b001 p hpa hpb c (by omega) hb1 hn63 hn87 X hX
    by_cases hb2 : c.val < 9
    · exact coarse_distinct_p025_b002 p hpa hpb c (by omega) hb2 hn63 hn87 X hX
    by_cases hb3 : c.val < 11
    · exact coarse_distinct_p025_b003 p hpa hpb c (by omega) hb3 hn63 hn87 X hX
    by_cases hb4 : c.val < 13
    · exact coarse_distinct_p025_b004 p hpa hpb c (by omega) hb4 hn63 hn87 X hX
    by_cases hb5 : c.val < 15
    · exact coarse_distinct_p025_b005 p hpa hpb c (by omega) hb5 hn63 hn87 X hX
    by_cases hb6 : c.val < 17
    · exact coarse_distinct_p025_b006 p hpa hpb c (by omega) hb6 hn63 hn87 X hX
    by_cases hb7 : c.val < 19
    · exact coarse_distinct_p025_b007 p hpa hpb c (by omega) hb7 hn63 hn87 X hX
    by_cases hb8 : c.val < 21
    · exact coarse_distinct_p025_b008 p hpa hpb c (by omega) hb8 hn63 hn87 X hX
    by_cases hb9 : c.val < 23
    · exact coarse_distinct_p025_b009 p hpa hpb c (by omega) hb9 hn63 hn87 X hX
    by_cases hb10 : c.val < 25
    · exact coarse_distinct_p025_b010 p hpa hpb c (by omega) hb10 hn63 hn87 X hX
    by_cases hb11 : c.val < 27
    · exact coarse_distinct_p025_b011 p hpa hpb c (by omega) hb11 hn63 hn87 X hX
    by_cases hb12 : c.val < 29
    · exact coarse_distinct_p025_b012 p hpa hpb c (by omega) hb12 hn63 hn87 X hX
    by_cases hb13 : c.val < 31
    · exact coarse_distinct_p025_b013 p hpa hpb c (by omega) hb13 hn63 hn87 X hX
    by_cases hb14 : c.val < 33
    · exact coarse_distinct_p025_b014 p hpa hpb c (by omega) hb14 hn63 hn87 X hX
    by_cases hb15 : c.val < 36
    · exact coarse_distinct_p025_b015 p hpa hpb c (by omega) hb15 hn63 hn87 X hX
    by_cases hb16 : c.val < 37
    · exact coarse_distinct_p025_b016 p hpa hpb c (by omega) hb16 hn63 hn87 X hX
    by_cases hb17 : c.val < 38
    · exact coarse_distinct_p025_b017 p hpa hpb c (by omega) hb17 hn63 hn87 X hX
    by_cases hb18 : c.val < 39
    · exact coarse_distinct_p025_b018 p hpa hpb c (by omega) hb18 hn63 hn87 X hX
    by_cases hb19 : c.val < 41
    · exact coarse_distinct_p025_b019 p hpa hpb c (by omega) hb19 hn63 hn87 X hX
    by_cases hb20 : c.val < 44
    · exact coarse_distinct_p025_b020 p hpa hpb c (by omega) hb20 hn63 hn87 X hX
    by_cases hb21 : c.val < 45
    · exact coarse_distinct_p025_b021 p hpa hpb c (by omega) hb21 hn63 hn87 X hX
    by_cases hb22 : c.val < 47
    · exact coarse_distinct_p025_b022 p hpa hpb c (by omega) hb22 hn63 hn87 X hX
    by_cases hb23 : c.val < 48
    · exact coarse_distinct_p025_b023 p hpa hpb c (by omega) hb23 hn63 hn87 X hX
    by_cases hb24 : c.val < 49
    · exact coarse_distinct_p025_b024 p hpa hpb c (by omega) hb24 hn63 hn87 X hX
    by_cases hb25 : c.val < 50
    · exact coarse_distinct_p025_b025 p hpa hpb c (by omega) hb25 hn63 hn87 X hX
    by_cases hb26 : c.val < 51
    · exact coarse_distinct_p025_b026 p hpa hpb c (by omega) hb26 hn63 hn87 X hX
    by_cases hb27 : c.val < 52
    · exact coarse_distinct_p025_b027 p hpa hpb c (by omega) hb27 hn63 hn87 X hX
    by_cases hb28 : c.val < 56
    · exact coarse_distinct_p025_b028 p hpa hpb c (by omega) hb28 hn63 hn87 X hX
    by_cases hb29 : c.val < 57
    · exact coarse_distinct_p025_b029 p hpa hpb c (by omega) hb29 hn63 hn87 X hX
    by_cases hb30 : c.val < 58
    · exact coarse_distinct_p025_b030 p hpa hpb c (by omega) hb30 hn63 hn87 X hX
    by_cases hb31 : c.val < 59
    · exact coarse_distinct_p025_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 60
    · exact coarse_distinct_p025_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 65
    · exact coarse_distinct_p025_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 68
    · exact coarse_distinct_p025_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 70
    · exact coarse_distinct_p025_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    by_cases hb36 : c.val < 72
    · exact coarse_distinct_p025_b036 p hpa hpb c (by omega) hb36 hn63 hn87 X hX
    by_cases hb37 : c.val < 75
    · exact coarse_distinct_p025_b037 p hpa hpb c (by omega) hb37 hn63 hn87 X hX
    by_cases hb38 : c.val < 76
    · exact coarse_distinct_p025_b038 p hpa hpb c (by omega) hb38 hn63 hn87 X hX
    by_cases hb39 : c.val < 78
    · exact coarse_distinct_p025_b039 p hpa hpb c (by omega) hb39 hn63 hn87 X hX
    by_cases hb40 : c.val < 80
    · exact coarse_distinct_p025_b040 p hpa hpb c (by omega) hb40 hn63 hn87 X hX
    by_cases hb41 : c.val < 82
    · exact coarse_distinct_p025_b041 p hpa hpb c (by omega) hb41 hn63 hn87 X hX
    by_cases hb42 : c.val < 85
    · exact coarse_distinct_p025_b042 p hpa hpb c (by omega) hb42 hn63 hn87 X hX
    exact coarse_distinct_p025_b043 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p025_positive63 p hpa hpb
    · exact coarse_distinct_p025_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) hex,
    positive_chart_ratio_of_cases p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (85/16 : ℝ) ≤ p) (hpb : p ≤ (87/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (200939/100000 : ℝ) (33069/20000 : ℝ) (81317/100000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p025 p hpa hpb

#print axioms solution
