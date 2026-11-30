-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p027
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T02:14:17.868591+00:00
-- url     : https://prove2.me/submissions/f07ec9ec-6cd1-46d3-b13b-45d59db9a5ed

import Theorems.hex_66.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b000
import Theorems.hex_26.hex_47.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b001
import Theorems.hex_1d.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b002
import Theorems.hex_96.hex_7f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b003
import Theorems.hex_4c.hex_bf.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b004
import Theorems.hex_fa.hex_da.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b005
import Theorems.hex_cb.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b006
import Theorems.hex_ae.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b007
import Theorems.hex_87.hex_5d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b008
import Theorems.hex_63.hex_ae.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b009
import Theorems.hex_8e.hex_c5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b010
import Theorems.hex_6b.hex_28.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b011
import Theorems.hex_f6.hex_45.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b012
import Theorems.hex_7e.hex_1b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b013
import Theorems.hex_c4.hex_73.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b014
import Theorems.hex_a1.hex_5e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b015
import Theorems.hex_b9.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b016
import Theorems.hex_c2.hex_98.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b017
import Theorems.hex_fe.hex_8a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b018
import Theorems.hex_5c.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b019
import Theorems.hex_9f.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b020
import Theorems.hex_bb.hex_5b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b021
import Theorems.hex_20.hex_99.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b022
import Theorems.hex_77.hex_06.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b023
import Theorems.hex_10.hex_9d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b024
import Theorems.hex_aa.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b025
import Theorems.hex_65.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b026
import Theorems.hex_06.hex_a2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b027
import Theorems.hex_ed.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b028
import Theorems.hex_b6.hex_28.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b029
import Theorems.hex_63.hex_1d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b030
import Theorems.hex_b3.hex_40.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b031
import Theorems.hex_0e.hex_bd.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b032
import Theorems.hex_99.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b033
import Theorems.hex_c8.hex_f1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b034
import Theorems.hex_88.hex_e9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b035
import Theorems.hex_48.hex_ae.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b036
import Theorems.hex_97.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b037
import Theorems.hex_04.hex_ea.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b038
import Theorems.hex_22.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b039
import Theorems.hex_e9.hex_52.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b040
import Theorems.hex_65.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_b041
import Theorems.hex_82.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_positive63
import Theorems.hex_93.hex_40.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p027_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p027 (p : ℝ) (hpa : (89/16 : ℝ) ≤ p) (hpb : p ≤ (91/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (211611/100000 : ℝ) (32523/20000 : ℝ) (20519/25000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (211611/100000 : ℝ) (32523/20000 : ℝ) (20519/25000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (211611/100000 : ℝ) (32523/20000 : ℝ) (20519/25000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact coarse_distinct_p027_b000 p hpa hpb c (by omega) hb0 hn63 hn87 X hX
    by_cases hb1 : c.val < 6
    · exact coarse_distinct_p027_b001 p hpa hpb c (by omega) hb1 hn63 hn87 X hX
    by_cases hb2 : c.val < 9
    · exact coarse_distinct_p027_b002 p hpa hpb c (by omega) hb2 hn63 hn87 X hX
    by_cases hb3 : c.val < 12
    · exact coarse_distinct_p027_b003 p hpa hpb c (by omega) hb3 hn63 hn87 X hX
    by_cases hb4 : c.val < 14
    · exact coarse_distinct_p027_b004 p hpa hpb c (by omega) hb4 hn63 hn87 X hX
    by_cases hb5 : c.val < 16
    · exact coarse_distinct_p027_b005 p hpa hpb c (by omega) hb5 hn63 hn87 X hX
    by_cases hb6 : c.val < 18
    · exact coarse_distinct_p027_b006 p hpa hpb c (by omega) hb6 hn63 hn87 X hX
    by_cases hb7 : c.val < 20
    · exact coarse_distinct_p027_b007 p hpa hpb c (by omega) hb7 hn63 hn87 X hX
    by_cases hb8 : c.val < 22
    · exact coarse_distinct_p027_b008 p hpa hpb c (by omega) hb8 hn63 hn87 X hX
    by_cases hb9 : c.val < 24
    · exact coarse_distinct_p027_b009 p hpa hpb c (by omega) hb9 hn63 hn87 X hX
    by_cases hb10 : c.val < 27
    · exact coarse_distinct_p027_b010 p hpa hpb c (by omega) hb10 hn63 hn87 X hX
    by_cases hb11 : c.val < 29
    · exact coarse_distinct_p027_b011 p hpa hpb c (by omega) hb11 hn63 hn87 X hX
    by_cases hb12 : c.val < 31
    · exact coarse_distinct_p027_b012 p hpa hpb c (by omega) hb12 hn63 hn87 X hX
    by_cases hb13 : c.val < 33
    · exact coarse_distinct_p027_b013 p hpa hpb c (by omega) hb13 hn63 hn87 X hX
    by_cases hb14 : c.val < 36
    · exact coarse_distinct_p027_b014 p hpa hpb c (by omega) hb14 hn63 hn87 X hX
    by_cases hb15 : c.val < 37
    · exact coarse_distinct_p027_b015 p hpa hpb c (by omega) hb15 hn63 hn87 X hX
    by_cases hb16 : c.val < 39
    · exact coarse_distinct_p027_b016 p hpa hpb c (by omega) hb16 hn63 hn87 X hX
    by_cases hb17 : c.val < 41
    · exact coarse_distinct_p027_b017 p hpa hpb c (by omega) hb17 hn63 hn87 X hX
    by_cases hb18 : c.val < 44
    · exact coarse_distinct_p027_b018 p hpa hpb c (by omega) hb18 hn63 hn87 X hX
    by_cases hb19 : c.val < 46
    · exact coarse_distinct_p027_b019 p hpa hpb c (by omega) hb19 hn63 hn87 X hX
    by_cases hb20 : c.val < 48
    · exact coarse_distinct_p027_b020 p hpa hpb c (by omega) hb20 hn63 hn87 X hX
    by_cases hb21 : c.val < 49
    · exact coarse_distinct_p027_b021 p hpa hpb c (by omega) hb21 hn63 hn87 X hX
    by_cases hb22 : c.val < 50
    · exact coarse_distinct_p027_b022 p hpa hpb c (by omega) hb22 hn63 hn87 X hX
    by_cases hb23 : c.val < 51
    · exact coarse_distinct_p027_b023 p hpa hpb c (by omega) hb23 hn63 hn87 X hX
    by_cases hb24 : c.val < 52
    · exact coarse_distinct_p027_b024 p hpa hpb c (by omega) hb24 hn63 hn87 X hX
    by_cases hb25 : c.val < 56
    · exact coarse_distinct_p027_b025 p hpa hpb c (by omega) hb25 hn63 hn87 X hX
    by_cases hb26 : c.val < 57
    · exact coarse_distinct_p027_b026 p hpa hpb c (by omega) hb26 hn63 hn87 X hX
    by_cases hb27 : c.val < 58
    · exact coarse_distinct_p027_b027 p hpa hpb c (by omega) hb27 hn63 hn87 X hX
    by_cases hb28 : c.val < 59
    · exact coarse_distinct_p027_b028 p hpa hpb c (by omega) hb28 hn63 hn87 X hX
    by_cases hb29 : c.val < 60
    · exact coarse_distinct_p027_b029 p hpa hpb c (by omega) hb29 hn63 hn87 X hX
    by_cases hb30 : c.val < 65
    · exact coarse_distinct_p027_b030 p hpa hpb c (by omega) hb30 hn63 hn87 X hX
    by_cases hb31 : c.val < 68
    · exact coarse_distinct_p027_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 70
    · exact coarse_distinct_p027_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 72
    · exact coarse_distinct_p027_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 75
    · exact coarse_distinct_p027_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 76
    · exact coarse_distinct_p027_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    by_cases hb36 : c.val < 78
    · exact coarse_distinct_p027_b036 p hpa hpb c (by omega) hb36 hn63 hn87 X hX
    by_cases hb37 : c.val < 80
    · exact coarse_distinct_p027_b037 p hpa hpb c (by omega) hb37 hn63 hn87 X hX
    by_cases hb38 : c.val < 82
    · exact coarse_distinct_p027_b038 p hpa hpb c (by omega) hb38 hn63 hn87 X hX
    by_cases hb39 : c.val < 83
    · exact coarse_distinct_p027_b039 p hpa hpb c (by omega) hb39 hn63 hn87 X hX
    by_cases hb40 : c.val < 85
    · exact coarse_distinct_p027_b040 p hpa hpb c (by omega) hb40 hn63 hn87 X hX
    exact coarse_distinct_p027_b041 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (211611/100000 : ℝ) (32523/20000 : ℝ) (20519/25000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p027_positive63 p hpa hpb
    · exact coarse_distinct_p027_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (211611/100000 : ℝ) (32523/20000 : ℝ) (20519/25000 : ℝ) hex,
    positive_chart_ratio_of_cases p (211611/100000 : ℝ) (32523/20000 : ℝ) (20519/25000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (89/16 : ℝ) ≤ p) (hpb : p ≤ (91/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (211611/100000 : ℝ) (32523/20000 : ℝ) (20519/25000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (211611/100000 : ℝ) (32523/20000 : ℝ) (20519/25000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p027 p hpa hpb

#print axioms solution
