-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff6.cutoff6
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-27T19:59:22.413789+00:00
-- url     : https://prove2.me/submissions/17a0667d-2534-4d40-bdb4-94ee1f6ae059

import Theorems.hex_35.hex_20.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w000
import Theorems.hex_1e.hex_89.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w001
import Theorems.hex_67.hex_4e.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w002
import Theorems.hex_dd.hex_fd.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w003
import Theorems.hex_f5.hex_32.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w004
import Theorems.hex_88.hex_da.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w005
import Theorems.hex_6e.hex_1d.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w006
import Theorems.hex_49.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w007
import Theorems.hex_84.hex_74.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w008
import Theorems.hex_b9.hex_44.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w009
import Theorems.hex_9e.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w010
import Theorems.hex_6d.hex_95.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w011
import Theorems.hex_31.hex_46.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w012
import Theorems.hex_3a.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w013
import Theorems.hex_57.hex_da.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w014
import Theorems.hex_9f.hex_cf.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w015
import Theorems.hex_26.hex_f5.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w016
import Theorems.hex_c2.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w017
import Theorems.hex_26.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w018
import Theorems.hex_7c.hex_f5.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w019
import Theorems.hex_de.hex_e1.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w020
import Theorems.hex_b8.hex_36.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w021
import Theorems.hex_f7.hex_d5.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w022
import Theorems.hex_e7.hex_e5.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w023
import Theorems.hex_17.hex_95.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w024
import Theorems.hex_af.hex_34.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w025
import Theorems.hex_90.hex_e1.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w026
import Theorems.hex_f7.hex_b4.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w027
import Theorems.hex_8d.hex_f3.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w028
import Theorems.hex_e3.hex_50.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w029
import Theorems.hex_48.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w030
import Theorems.hex_47.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w031
import Theorems.hex_c9.hex_ba.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w032
import Theorems.hex_1d.hex_35.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w033
import Theorems.hex_0a.hex_18.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w034
import Theorems.hex_1c.hex_f7.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w035
import Theorems.hex_05.hex_f7.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w036
import Theorems.hex_ab.hex_99.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w037
import Theorems.hex_d5.hex_41.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w038
import Theorems.hex_bb.hex_e5.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w039
import Theorems.hex_82.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w040
import Theorems.hex_e3.hex_18.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w041
import Theorems.hex_65.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w042
import Theorems.hex_02.hex_6f.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w043
import Theorems.hex_5f.hex_00.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w044
import Theorems.hex_d4.hex_01.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w045
import Theorems.hex_a0.hex_25.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w046
import Theorems.hex_77.hex_7c.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w047
import Theorems.hex_45.hex_3d.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w048
import Theorems.hex_f0.hex_58.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w049
import Theorems.hex_c4.hex_e2.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w050
import Theorems.hex_0d.hex_67.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w051
import Theorems.hex_0b.hex_32.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w052
import Theorems.hex_90.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w053
import Theorems.hex_b0.hex_16.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w054
import Theorems.hex_04.hex_c3.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w055
import Theorems.hex_d1.hex_f8.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w056
import Theorems.hex_e1.hex_aa.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w057
import Theorems.hex_6d.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w058
import Theorems.hex_6e.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w059
import Theorems.hex_6f.hex_d9.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w060
import Theorems.hex_ab.hex_f7.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w061
import Theorems.hex_d1.hex_b4.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w062
import Theorems.hex_23.hex_6b.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w063
import Theorems.hex_de.hex_c5.Thm_HlawkaSchatten_DiagonalCutoff6_real_three_w064
import Theorems.hex_90.hex_46.Thm_HlawkaSchatten_DiagonalCutoff8_cutoff8
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Mathlib.Tactic.Linarith
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxRecDepth 10000
theorem solution :
    ∀ p : ℝ, 6 ≤ p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
        (cyclicConstant p) := by
  intro p hp
  by_cases hp8 : 8 ≤ p
  · exact HlawkaSchatten.DiagonalCutoff8.cutoff8 p hp8
  apply HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p (by linarith only [hp])
  by_cases h0 : p ≤ (385/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w000 p (by linarith only [hp]) h0
  by_cases h1 : p ≤ (193/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w001 p (by linarith only [h0]) h1
  by_cases h2 : p ≤ (387/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w002 p (by linarith only [h1]) h2
  by_cases h3 : p ≤ (97/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w003 p (by linarith only [h2]) h3
  by_cases h4 : p ≤ (389/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w004 p (by linarith only [h3]) h4
  by_cases h5 : p ≤ (195/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w005 p (by linarith only [h4]) h5
  by_cases h6 : p ≤ (391/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w006 p (by linarith only [h5]) h6
  by_cases h7 : p ≤ (49/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w007 p (by linarith only [h6]) h7
  by_cases h8 : p ≤ (393/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w008 p (by linarith only [h7]) h8
  by_cases h9 : p ≤ (197/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w009 p (by linarith only [h8]) h9
  by_cases h10 : p ≤ (395/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w010 p (by linarith only [h9]) h10
  by_cases h11 : p ≤ (99/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w011 p (by linarith only [h10]) h11
  by_cases h12 : p ≤ (397/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w012 p (by linarith only [h11]) h12
  by_cases h13 : p ≤ (199/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w013 p (by linarith only [h12]) h13
  by_cases h14 : p ≤ (399/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w014 p (by linarith only [h13]) h14
  by_cases h15 : p ≤ (25/4 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w015 p (by linarith only [h14]) h15
  by_cases h16 : p ≤ (401/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w016 p (by linarith only [h15]) h16
  by_cases h17 : p ≤ (201/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w017 p (by linarith only [h16]) h17
  by_cases h18 : p ≤ (403/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w018 p (by linarith only [h17]) h18
  by_cases h19 : p ≤ (101/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w019 p (by linarith only [h18]) h19
  by_cases h20 : p ≤ (405/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w020 p (by linarith only [h19]) h20
  by_cases h21 : p ≤ (203/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w021 p (by linarith only [h20]) h21
  by_cases h22 : p ≤ (407/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w022 p (by linarith only [h21]) h22
  by_cases h23 : p ≤ (51/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w023 p (by linarith only [h22]) h23
  by_cases h24 : p ≤ (409/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w024 p (by linarith only [h23]) h24
  by_cases h25 : p ≤ (205/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w025 p (by linarith only [h24]) h25
  by_cases h26 : p ≤ (411/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w026 p (by linarith only [h25]) h26
  by_cases h27 : p ≤ (103/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w027 p (by linarith only [h26]) h27
  by_cases h28 : p ≤ (207/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w028 p (by linarith only [h27]) h28
  by_cases h29 : p ≤ (13/2 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w029 p (by linarith only [h28]) h29
  by_cases h30 : p ≤ (209/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w030 p (by linarith only [h29]) h30
  by_cases h31 : p ≤ (105/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w031 p (by linarith only [h30]) h31
  by_cases h32 : p ≤ (211/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w032 p (by linarith only [h31]) h32
  by_cases h33 : p ≤ (53/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w033 p (by linarith only [h32]) h33
  by_cases h34 : p ≤ (213/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w034 p (by linarith only [h33]) h34
  by_cases h35 : p ≤ (107/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w035 p (by linarith only [h34]) h35
  by_cases h36 : p ≤ (215/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w036 p (by linarith only [h35]) h36
  by_cases h37 : p ≤ (27/4 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w037 p (by linarith only [h36]) h37
  by_cases h38 : p ≤ (217/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w038 p (by linarith only [h37]) h38
  by_cases h39 : p ≤ (109/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w039 p (by linarith only [h38]) h39
  by_cases h40 : p ≤ (219/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w040 p (by linarith only [h39]) h40
  by_cases h41 : p ≤ (55/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w041 p (by linarith only [h40]) h41
  by_cases h42 : p ≤ (221/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w042 p (by linarith only [h41]) h42
  by_cases h43 : p ≤ (111/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w043 p (by linarith only [h42]) h43
  by_cases h44 : p ≤ (223/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w044 p (by linarith only [h43]) h44
  by_cases h45 : p ≤ (7 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w045 p (by linarith only [h44]) h45
  by_cases h46 : p ≤ (225/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w046 p (by linarith only [h45]) h46
  by_cases h47 : p ≤ (113/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w047 p (by linarith only [h46]) h47
  by_cases h48 : p ≤ (227/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w048 p (by linarith only [h47]) h48
  by_cases h49 : p ≤ (57/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w049 p (by linarith only [h48]) h49
  by_cases h50 : p ≤ (229/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w050 p (by linarith only [h49]) h50
  by_cases h51 : p ≤ (115/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w051 p (by linarith only [h50]) h51
  by_cases h52 : p ≤ (29/4 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w052 p (by linarith only [h51]) h52
  by_cases h53 : p ≤ (117/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w053 p (by linarith only [h52]) h53
  by_cases h54 : p ≤ (59/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w054 p (by linarith only [h53]) h54
  by_cases h55 : p ≤ (119/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w055 p (by linarith only [h54]) h55
  by_cases h56 : p ≤ (15/2 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w056 p (by linarith only [h55]) h56
  by_cases h57 : p ≤ (121/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w057 p (by linarith only [h56]) h57
  by_cases h58 : p ≤ (61/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w058 p (by linarith only [h57]) h58
  by_cases h59 : p ≤ (123/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w059 p (by linarith only [h58]) h59
  by_cases h60 : p ≤ (31/4 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w060 p (by linarith only [h59]) h60
  by_cases h61 : p ≤ (125/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w061 p (by linarith only [h60]) h61
  by_cases h62 : p ≤ (63/8 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w062 p (by linarith only [h61]) h62
  by_cases h63 : p ≤ (127/16 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff6.real_three_w063 p (by linarith only [h62]) h63
  exact HlawkaSchatten.DiagonalCutoff6.real_three_w064 p (by linarith only [h63]) (by linarith only [hp8])

#print axioms solution
