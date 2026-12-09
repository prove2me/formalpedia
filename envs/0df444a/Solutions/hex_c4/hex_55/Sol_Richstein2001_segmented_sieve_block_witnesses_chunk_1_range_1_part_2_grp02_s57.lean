-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s57
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:42:46.371666+00:00
-- url     : https://prove2.me/submissions/7c125dfe-2ea0-4a7d-94fd-622b2f707ce7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d5.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2801
import Theorems.hex_b1.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2802
import Theorems.hex_7e.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2803
import Theorems.hex_79.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2804
import Theorems.hex_b9.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2805
import Theorems.hex_0e.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2806
import Theorems.hex_30.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2807
import Theorems.hex_60.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2808
import Theorems.hex_12.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2809
import Theorems.hex_c5.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2810
import Theorems.hex_b8.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2811
import Theorems.hex_bb.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2812
import Theorems.hex_34.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2813
import Theorems.hex_85.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2814
import Theorems.hex_1c.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2815
import Theorems.hex_a9.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2816
import Theorems.hex_53.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2817
import Theorems.hex_40.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2818
import Theorems.hex_7c.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2819
import Theorems.hex_a6.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2820
import Theorems.hex_2e.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2821
import Theorems.hex_9c.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2822
import Theorems.hex_42.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2823
import Theorems.hex_40.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2824
import Theorems.hex_7f.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2825
import Theorems.hex_49.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2826
import Theorems.hex_6a.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2827
import Theorems.hex_84.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2828
import Theorems.hex_18.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2829
import Theorems.hex_5f.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2830
import Theorems.hex_85.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2831
import Theorems.hex_24.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2832
import Theorems.hex_75.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2833
import Theorems.hex_75.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2834
import Theorems.hex_e4.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2835
import Theorems.hex_b1.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2836
import Theorems.hex_8b.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2837
import Theorems.hex_1a.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2838
import Theorems.hex_e4.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2839
import Theorems.hex_a3.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2840
import Theorems.hex_83.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2841
import Theorems.hex_cd.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2842
import Theorems.hex_b0.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2843
import Theorems.hex_d6.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2844
import Theorems.hex_41.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2845
import Theorems.hex_d2.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2846
import Theorems.hex_1c.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2847
import Theorems.hex_d5.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2848
import Theorems.hex_c9.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2849
import Theorems.hex_3f.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s57` (blocks [51068000, 51068500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51068000 <= b) (hhi : b < 51068500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51068250 with h24 | h24
  · rcases Nat.lt_or_ge b 51068130 with h12 | h12
    · rcases Nat.lt_or_ge b 51068070 with h6 | h6
      · rcases Nat.lt_or_ge b 51068040 with h3 | h3
        · rcases Nat.lt_or_ge b 51068020 with h1 | h1
          · rcases Nat.lt_or_ge b 51068010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2801 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2802 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51068030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2803 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2804 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51068060 with h5 | h5
          · rcases Nat.lt_or_ge b 51068050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2805 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2806 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2807 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51068100 with h9 | h9
        · rcases Nat.lt_or_ge b 51068090 with h8 | h8
          · rcases Nat.lt_or_ge b 51068080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2808 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2809 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2810 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51068120 with h11 | h11
          · rcases Nat.lt_or_ge b 51068110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2811 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2812 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2813 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51068190 with h18 | h18
      · rcases Nat.lt_or_ge b 51068160 with h15 | h15
        · rcases Nat.lt_or_ge b 51068150 with h14 | h14
          · rcases Nat.lt_or_ge b 51068140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2814 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2815 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2816 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51068180 with h17 | h17
          · rcases Nat.lt_or_ge b 51068170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2817 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2818 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2819 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51068220 with h21 | h21
        · rcases Nat.lt_or_ge b 51068210 with h20 | h20
          · rcases Nat.lt_or_ge b 51068200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2820 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2821 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2822 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51068240 with h23 | h23
          · rcases Nat.lt_or_ge b 51068230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2823 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2824 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2825 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51068380 with h37 | h37
    · rcases Nat.lt_or_ge b 51068320 with h31 | h31
      · rcases Nat.lt_or_ge b 51068290 with h28 | h28
        · rcases Nat.lt_or_ge b 51068270 with h26 | h26
          · rcases Nat.lt_or_ge b 51068260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2826 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2827 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51068280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2828 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2829 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51068310 with h30 | h30
          · rcases Nat.lt_or_ge b 51068300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2830 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2831 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2832 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51068350 with h34 | h34
        · rcases Nat.lt_or_ge b 51068340 with h33 | h33
          · rcases Nat.lt_or_ge b 51068330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2833 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2834 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2835 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51068370 with h36 | h36
          · rcases Nat.lt_or_ge b 51068360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2836 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2837 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2838 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51068440 with h43 | h43
      · rcases Nat.lt_or_ge b 51068410 with h40 | h40
        · rcases Nat.lt_or_ge b 51068400 with h39 | h39
          · rcases Nat.lt_or_ge b 51068390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2839 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2840 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2841 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51068430 with h42 | h42
          · rcases Nat.lt_or_ge b 51068420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2842 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2843 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2844 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51068470 with h46 | h46
        · rcases Nat.lt_or_ge b 51068460 with h45 | h45
          · rcases Nat.lt_or_ge b 51068450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2845 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2846 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2847 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51068490 with h48 | h48
          · rcases Nat.lt_or_ge b 51068480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2848 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2849 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k2850 b hb (by omega) (by omega)
