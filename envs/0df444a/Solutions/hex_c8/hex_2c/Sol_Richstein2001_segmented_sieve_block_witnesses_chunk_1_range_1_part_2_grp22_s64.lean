-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s64
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T16:24:42.768409+00:00
-- url     : https://prove2.me/submissions/e29bf8f7-2d58-4bc4-ac7c-0ab87c6896db

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_77.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3151
import Theorems.hex_96.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3152
import Theorems.hex_1c.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3153
import Theorems.hex_8e.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3154
import Theorems.hex_cb.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3155
import Theorems.hex_6c.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3156
import Theorems.hex_ee.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3157
import Theorems.hex_0a.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3158
import Theorems.hex_b0.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3159
import Theorems.hex_7b.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3160
import Theorems.hex_26.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3161
import Theorems.hex_8c.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3162
import Theorems.hex_88.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3163
import Theorems.hex_2c.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3164
import Theorems.hex_e9.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3165
import Theorems.hex_8b.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3166
import Theorems.hex_93.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3167
import Theorems.hex_44.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3168
import Theorems.hex_fb.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3169
import Theorems.hex_9b.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3170
import Theorems.hex_df.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3171
import Theorems.hex_60.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3172
import Theorems.hex_93.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3173
import Theorems.hex_d9.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3174
import Theorems.hex_78.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3175
import Theorems.hex_22.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3176
import Theorems.hex_b1.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3177
import Theorems.hex_9e.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3178
import Theorems.hex_5d.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3179
import Theorems.hex_22.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3180
import Theorems.hex_2e.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3181
import Theorems.hex_b5.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3182
import Theorems.hex_0b.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3183
import Theorems.hex_ac.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3184
import Theorems.hex_c6.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3185
import Theorems.hex_7b.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3186
import Theorems.hex_59.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3187
import Theorems.hex_f1.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3188
import Theorems.hex_91.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3189
import Theorems.hex_c1.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3190
import Theorems.hex_f0.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3191
import Theorems.hex_bc.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3192
import Theorems.hex_ce.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3193
import Theorems.hex_07.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3194
import Theorems.hex_fc.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3195
import Theorems.hex_76.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3196
import Theorems.hex_d8.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3197
import Theorems.hex_2d.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3198
import Theorems.hex_f6.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3199
import Theorems.hex_ef.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s64` (blocks [51871500, 51872000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51871500 <= b) (hhi : b < 51872000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51871750 with h24 | h24
  · rcases Nat.lt_or_ge b 51871630 with h12 | h12
    · rcases Nat.lt_or_ge b 51871570 with h6 | h6
      · rcases Nat.lt_or_ge b 51871540 with h3 | h3
        · rcases Nat.lt_or_ge b 51871520 with h1 | h1
          · rcases Nat.lt_or_ge b 51871510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3151 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3152 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51871530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3153 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3154 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51871560 with h5 | h5
          · rcases Nat.lt_or_ge b 51871550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3155 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3156 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3157 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51871600 with h9 | h9
        · rcases Nat.lt_or_ge b 51871590 with h8 | h8
          · rcases Nat.lt_or_ge b 51871580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3158 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3159 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3160 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51871620 with h11 | h11
          · rcases Nat.lt_or_ge b 51871610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3161 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3162 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3163 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51871690 with h18 | h18
      · rcases Nat.lt_or_ge b 51871660 with h15 | h15
        · rcases Nat.lt_or_ge b 51871650 with h14 | h14
          · rcases Nat.lt_or_ge b 51871640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3164 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3165 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3166 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51871680 with h17 | h17
          · rcases Nat.lt_or_ge b 51871670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3167 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3168 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3169 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51871720 with h21 | h21
        · rcases Nat.lt_or_ge b 51871710 with h20 | h20
          · rcases Nat.lt_or_ge b 51871700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3170 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3171 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3172 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51871740 with h23 | h23
          · rcases Nat.lt_or_ge b 51871730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3173 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3174 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3175 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51871880 with h37 | h37
    · rcases Nat.lt_or_ge b 51871820 with h31 | h31
      · rcases Nat.lt_or_ge b 51871790 with h28 | h28
        · rcases Nat.lt_or_ge b 51871770 with h26 | h26
          · rcases Nat.lt_or_ge b 51871760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3176 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3177 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51871780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3178 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3179 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51871810 with h30 | h30
          · rcases Nat.lt_or_ge b 51871800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3180 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3181 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3182 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51871850 with h34 | h34
        · rcases Nat.lt_or_ge b 51871840 with h33 | h33
          · rcases Nat.lt_or_ge b 51871830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3183 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3184 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3185 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51871870 with h36 | h36
          · rcases Nat.lt_or_ge b 51871860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3186 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3187 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3188 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51871940 with h43 | h43
      · rcases Nat.lt_or_ge b 51871910 with h40 | h40
        · rcases Nat.lt_or_ge b 51871900 with h39 | h39
          · rcases Nat.lt_or_ge b 51871890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3189 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3190 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3191 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51871930 with h42 | h42
          · rcases Nat.lt_or_ge b 51871920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3192 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3193 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3194 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51871970 with h46 | h46
        · rcases Nat.lt_or_ge b 51871960 with h45 | h45
          · rcases Nat.lt_or_ge b 51871950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3195 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3196 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3197 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51871990 with h48 | h48
          · rcases Nat.lt_or_ge b 51871980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3198 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3199 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k3200 b hb (by omega) (by omega)
