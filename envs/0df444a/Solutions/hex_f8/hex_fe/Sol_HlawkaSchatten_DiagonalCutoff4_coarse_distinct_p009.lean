-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p009
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T22:01:09.497253+00:00
-- url     : https://prove2.me/submissions/ed1103b1-d7c7-41a8-b196-73bf5209135b

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_52.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_chart_weaken_parameters
import Theorems.hex_f1.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b000
import Theorems.hex_01.hex_6f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b001
import Theorems.hex_61.hex_91.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b002
import Theorems.hex_64.hex_ee.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b003
import Theorems.hex_e1.hex_de.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b004
import Theorems.hex_cc.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p009_b005
import Theorems.hex_d9.hex_eb.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b006
import Theorems.hex_3e.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p009_b007
import Theorems.hex_eb.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p009_b008
import Theorems.hex_55.hex_91.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b010
import Theorems.hex_9a.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b011
import Theorems.hex_98.hex_a4.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b012
import Theorems.hex_51.hex_2c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b013
import Theorems.hex_3c.hex_d5.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b014
import Theorems.hex_ee.hex_a6.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b015
import Theorems.hex_09.hex_74.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b016
import Theorems.hex_98.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b017
import Theorems.hex_a4.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b018
import Theorems.hex_18.hex_77.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b019
import Theorems.hex_4e.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b020
import Theorems.hex_42.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b021
import Theorems.hex_3f.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b022
import Theorems.hex_0f.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b023
import Theorems.hex_f5.hex_e4.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b024
import Theorems.hex_34.hex_b4.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b025
import Theorems.hex_aa.hex_f9.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p008_b026
import Theorems.hex_5d.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b026
import Theorems.hex_e4.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b027
import Theorems.hex_64.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b028
import Theorems.hex_11.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b029
import Theorems.hex_03.hex_1f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b030
import Theorems.hex_ad.hex_b5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b031
import Theorems.hex_55.hex_ac.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b032
import Theorems.hex_0d.hex_44.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b033
import Theorems.hex_52.hex_83.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b034
import Theorems.hex_bf.hex_d6.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b035
import Theorems.hex_2c.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b036
import Theorems.hex_2d.hex_8b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b037
import Theorems.hex_a5.hex_f6.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_b038
import Theorems.hex_48.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_positive63
import Theorems.hex_c0.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p009 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) :
    (∀ X orders signs, OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact wide_coarse_distinct_p008_b000 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb1 : c.val < 5
    · exact wide_coarse_distinct_p008_b001 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb2 : c.val < 7
    · exact wide_coarse_distinct_p008_b002 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb3 : c.val < 9
    · exact wide_coarse_distinct_p008_b003 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb4 : c.val < 11
    · exact wide_coarse_distinct_p008_b004 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb5 : c.val < 13
    · exact wide_coarse_distinct_p009_b005 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb6 : c.val < 15
    · exact wide_coarse_distinct_p008_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb7 : c.val < 17
    · exact wide_coarse_distinct_p009_b007 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb8 : c.val < 19
    · exact wide_coarse_distinct_p009_b008 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb9 : c.val < 20
    · exact wide_coarse_distinct_p008_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb10 : c.val < 21
    · exact wide_coarse_distinct_p008_b011 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb11 : c.val < 22
    · exact wide_coarse_distinct_p008_b012 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb12 : c.val < 25
    · exact wide_coarse_distinct_p008_b013 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb13 : c.val < 26
    · exact wide_coarse_distinct_p008_b014 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb14 : c.val < 27
    · exact wide_coarse_distinct_p008_b015 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb15 : c.val < 28
    · exact wide_coarse_distinct_p008_b016 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb16 : c.val < 29
    · exact wide_coarse_distinct_p008_b017 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb17 : c.val < 30
    · exact wide_coarse_distinct_p008_b018 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb18 : c.val < 32
    · exact wide_coarse_distinct_p008_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb19 : c.val < 34
    · exact wide_coarse_distinct_p008_b020 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb20 : c.val < 37
    · exact wide_coarse_distinct_p008_b021 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb21 : c.val < 38
    · exact wide_coarse_distinct_p008_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb22 : c.val < 41
    · exact wide_coarse_distinct_p008_b023 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb23 : c.val < 43
    · exact wide_coarse_distinct_p008_b024 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb24 : c.val < 44
    · exact wide_coarse_distinct_p008_b025 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb25 : c.val < 46
    · exact wide_coarse_distinct_p008_b026 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb26 : c.val < 54
    · exact coarse_distinct_p009_b026 p hpa hpb c (by omega) hb26 hn63 hn87 X hX
    by_cases hb27 : c.val < 62
    · exact coarse_distinct_p009_b027 p hpa hpb c (by omega) hb27 hn63 hn87 X hX
    by_cases hb28 : c.val < 66
    · exact coarse_distinct_p009_b028 p hpa hpb c (by omega) hb28 hn63 hn87 X hX
    by_cases hb29 : c.val < 68
    · exact coarse_distinct_p009_b029 p hpa hpb c (by omega) hb29 hn63 hn87 X hX
    by_cases hb30 : c.val < 69
    · exact coarse_distinct_p009_b030 p hpa hpb c (by omega) hb30 hn63 hn87 X hX
    by_cases hb31 : c.val < 70
    · exact coarse_distinct_p009_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 71
    · exact coarse_distinct_p009_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 73
    · exact coarse_distinct_p009_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 77
    · exact coarse_distinct_p009_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 79
    · exact coarse_distinct_p009_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    by_cases hb36 : c.val < 81
    · exact coarse_distinct_p009_b036 p hpa hpb c (by omega) hb36 hn63 hn87 X hX
    by_cases hb37 : c.val < 85
    · exact coarse_distinct_p009_b037 p hpa hpb c (by omega) hb37 hn63 hn87 X hX
    exact coarse_distinct_p009_b038 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p009_positive63 p hpa hpb
    · exact coarse_distinct_p009_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) hex,
    positive_chart_ratio_of_cases p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) :
    (∀ X orders signs, OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p009 p hpa hpb

#print axioms solution
