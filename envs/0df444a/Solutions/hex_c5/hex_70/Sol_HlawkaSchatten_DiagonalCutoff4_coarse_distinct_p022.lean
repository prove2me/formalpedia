-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p022
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:44:58.658506+00:00
-- url     : https://prove2.me/submissions/d1b35791-a86e-49ec-a709-c266d387f4b9

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_52.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_chart_weaken_parameters
import Theorems.hex_49.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b000
import Theorems.hex_21.hex_ad.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b001
import Theorems.hex_c7.hex_ea.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b002
import Theorems.hex_bd.hex_e9.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b003
import Theorems.hex_a5.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b004
import Theorems.hex_aa.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b005
import Theorems.hex_05.hex_4a.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b006
import Theorems.hex_b5.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b007
import Theorems.hex_97.hex_06.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b008
import Theorems.hex_60.hex_96.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b009
import Theorems.hex_c1.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b010
import Theorems.hex_41.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b011
import Theorems.hex_e9.hex_05.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b012
import Theorems.hex_5c.hex_d6.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b013
import Theorems.hex_86.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b014
import Theorems.hex_77.hex_88.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b015
import Theorems.hex_7e.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b016
import Theorems.hex_c1.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b017
import Theorems.hex_da.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b018
import Theorems.hex_b4.hex_7c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b019
import Theorems.hex_5e.hex_12.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b020
import Theorems.hex_35.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b021
import Theorems.hex_91.hex_7c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b022
import Theorems.hex_88.hex_00.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b023
import Theorems.hex_49.hex_46.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b024
import Theorems.hex_3a.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b025
import Theorems.hex_6d.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b026
import Theorems.hex_9f.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b027
import Theorems.hex_27.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b028
import Theorems.hex_f0.hex_3f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p022_b029
import Theorems.hex_0f.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b030
import Theorems.hex_91.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b031
import Theorems.hex_03.hex_a0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b032
import Theorems.hex_ab.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b033
import Theorems.hex_b6.hex_2e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b034
import Theorems.hex_f5.hex_1e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b035
import Theorems.hex_3c.hex_91.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b036
import Theorems.hex_46.hex_72.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b037
import Theorems.hex_9f.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b038
import Theorems.hex_df.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b039
import Theorems.hex_44.hex_3d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b040
import Theorems.hex_e4.hex_b7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b041
import Theorems.hex_e5.hex_b6.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b042
import Theorems.hex_f8.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b043
import Theorems.hex_46.hex_6f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b044
import Theorems.hex_c9.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b045
import Theorems.hex_1b.hex_9f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_b046
import Theorems.hex_e9.hex_4e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_positive63
import Theorems.hex_a1.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p022_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p022 (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact wide_coarse_distinct_p022_b000 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb1 : c.val < 6
    · exact wide_coarse_distinct_p021_b001 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb2 : c.val < 9
    · exact wide_coarse_distinct_p022_b002 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb3 : c.val < 11
    · exact wide_coarse_distinct_p022_b003 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb4 : c.val < 13
    · exact wide_coarse_distinct_p021_b004 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb5 : c.val < 15
    · exact wide_coarse_distinct_p022_b005 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb6 : c.val < 17
    · exact wide_coarse_distinct_p021_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb7 : c.val < 19
    · exact wide_coarse_distinct_p021_b007 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb8 : c.val < 21
    · exact wide_coarse_distinct_p022_b008 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb9 : c.val < 22
    · exact wide_coarse_distinct_p022_b009 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb10 : c.val < 23
    · exact wide_coarse_distinct_p022_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb11 : c.val < 25
    · exact wide_coarse_distinct_p022_b011 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb12 : c.val < 27
    · exact wide_coarse_distinct_p021_b012 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb13 : c.val < 29
    · exact wide_coarse_distinct_p022_b013 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb14 : c.val < 30
    · exact wide_coarse_distinct_p022_b014 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb15 : c.val < 31
    · exact wide_coarse_distinct_p022_b015 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb16 : c.val < 33
    · exact wide_coarse_distinct_p022_b016 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb17 : c.val < 36
    · exact wide_coarse_distinct_p022_b017 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb18 : c.val < 37
    · exact wide_coarse_distinct_p022_b018 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb19 : c.val < 38
    · exact wide_coarse_distinct_p022_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb20 : c.val < 39
    · exact wide_coarse_distinct_p022_b020 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb21 : c.val < 41
    · exact wide_coarse_distinct_p022_b021 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb22 : c.val < 44
    · exact wide_coarse_distinct_p021_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb23 : c.val < 45
    · exact wide_coarse_distinct_p022_b023 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb24 : c.val < 46
    · exact coarse_distinct_p022_b024 p hpa hpb c (by omega) hb24 hn63 hn87 X hX
    by_cases hb25 : c.val < 47
    · exact coarse_distinct_p022_b025 p hpa hpb c (by omega) hb25 hn63 hn87 X hX
    by_cases hb26 : c.val < 48
    · exact wide_coarse_distinct_p021_b026 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb27 : c.val < 49
    · exact wide_coarse_distinct_p021_b027 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb28 : c.val < 50
    · exact wide_coarse_distinct_p022_b028 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb29 : c.val < 51
    · exact wide_coarse_distinct_p022_b029 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb30 : c.val < 52
    · exact wide_coarse_distinct_p021_b030 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb31 : c.val < 56
    · exact coarse_distinct_p022_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 57
    · exact coarse_distinct_p022_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 58
    · exact coarse_distinct_p022_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 59
    · exact coarse_distinct_p022_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 60
    · exact coarse_distinct_p022_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    by_cases hb36 : c.val < 65
    · exact coarse_distinct_p022_b036 p hpa hpb c (by omega) hb36 hn63 hn87 X hX
    by_cases hb37 : c.val < 68
    · exact coarse_distinct_p022_b037 p hpa hpb c (by omega) hb37 hn63 hn87 X hX
    by_cases hb38 : c.val < 70
    · exact coarse_distinct_p022_b038 p hpa hpb c (by omega) hb38 hn63 hn87 X hX
    by_cases hb39 : c.val < 72
    · exact coarse_distinct_p022_b039 p hpa hpb c (by omega) hb39 hn63 hn87 X hX
    by_cases hb40 : c.val < 75
    · exact coarse_distinct_p022_b040 p hpa hpb c (by omega) hb40 hn63 hn87 X hX
    by_cases hb41 : c.val < 76
    · exact coarse_distinct_p022_b041 p hpa hpb c (by omega) hb41 hn63 hn87 X hX
    by_cases hb42 : c.val < 78
    · exact coarse_distinct_p022_b042 p hpa hpb c (by omega) hb42 hn63 hn87 X hX
    by_cases hb43 : c.val < 80
    · exact coarse_distinct_p022_b043 p hpa hpb c (by omega) hb43 hn63 hn87 X hX
    by_cases hb44 : c.val < 82
    · exact coarse_distinct_p022_b044 p hpa hpb c (by omega) hb44 hn63 hn87 X hX
    by_cases hb45 : c.val < 85
    · exact coarse_distinct_p022_b045 p hpa hpb c (by omega) hb45 hn63 hn87 X hX
    exact coarse_distinct_p022_b046 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p022_positive63 p hpa hpb
    · exact coarse_distinct_p022_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) hex,
    positive_chart_ratio_of_cases p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (41/8 : ℝ) ≤ p) (hpb : p ≤ (83/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (19299/10000 : ℝ) (167697/100000 : ℝ) (2522/3125 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p022 p hpa hpb

#print axioms solution
