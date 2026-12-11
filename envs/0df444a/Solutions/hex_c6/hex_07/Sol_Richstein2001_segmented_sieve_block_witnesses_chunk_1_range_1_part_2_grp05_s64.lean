-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s64
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-11T12:32:11.828476+00:00
-- url     : https://prove2.me/submissions/402f4b86-764c-445d-b2a6-c28a00264f21

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_19.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3151
import Theorems.hex_14.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3152
import Theorems.hex_13.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3153
import Theorems.hex_ef.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3154
import Theorems.hex_a8.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3155
import Theorems.hex_93.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3156
import Theorems.hex_0b.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3157
import Theorems.hex_6a.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3158
import Theorems.hex_85.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3159
import Theorems.hex_7c.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3160
import Theorems.hex_3b.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3161
import Theorems.hex_bb.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3162
import Theorems.hex_2b.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3163
import Theorems.hex_8f.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3164
import Theorems.hex_cb.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3165
import Theorems.hex_99.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3166
import Theorems.hex_d7.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3167
import Theorems.hex_9c.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3168
import Theorems.hex_36.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3169
import Theorems.hex_ae.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3170
import Theorems.hex_e8.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3171
import Theorems.hex_b4.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3172
import Theorems.hex_e6.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3173
import Theorems.hex_4c.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3174
import Theorems.hex_c3.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3175
import Theorems.hex_43.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3176
import Theorems.hex_d5.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3177
import Theorems.hex_72.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3178
import Theorems.hex_04.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3179
import Theorems.hex_b2.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3180
import Theorems.hex_4e.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3181
import Theorems.hex_c5.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3182
import Theorems.hex_ed.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3183
import Theorems.hex_d0.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3184
import Theorems.hex_86.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3185
import Theorems.hex_1b.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3186
import Theorems.hex_df.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3187
import Theorems.hex_38.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3188
import Theorems.hex_45.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3189
import Theorems.hex_92.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3190
import Theorems.hex_e6.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3191
import Theorems.hex_f8.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3192
import Theorems.hex_bf.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3193
import Theorems.hex_aa.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3194
import Theorems.hex_e7.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3195
import Theorems.hex_f3.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3196
import Theorems.hex_2a.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3197
import Theorems.hex_fd.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3198
import Theorems.hex_e1.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3199
import Theorems.hex_69.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_s64` (blocks [51191500, 51192000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51191500 <= b) (hhi : b < 51192000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51191750 with h24 | h24
  · rcases Nat.lt_or_ge b 51191630 with h12 | h12
    · rcases Nat.lt_or_ge b 51191570 with h6 | h6
      · rcases Nat.lt_or_ge b 51191540 with h3 | h3
        · rcases Nat.lt_or_ge b 51191520 with h1 | h1
          · rcases Nat.lt_or_ge b 51191510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3151 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3152 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51191530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3153 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3154 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51191560 with h5 | h5
          · rcases Nat.lt_or_ge b 51191550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3155 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3156 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3157 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51191600 with h9 | h9
        · rcases Nat.lt_or_ge b 51191590 with h8 | h8
          · rcases Nat.lt_or_ge b 51191580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3158 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3159 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3160 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51191620 with h11 | h11
          · rcases Nat.lt_or_ge b 51191610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3161 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3162 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3163 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51191690 with h18 | h18
      · rcases Nat.lt_or_ge b 51191660 with h15 | h15
        · rcases Nat.lt_or_ge b 51191650 with h14 | h14
          · rcases Nat.lt_or_ge b 51191640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3164 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3165 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3166 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51191680 with h17 | h17
          · rcases Nat.lt_or_ge b 51191670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3167 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3168 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3169 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51191720 with h21 | h21
        · rcases Nat.lt_or_ge b 51191710 with h20 | h20
          · rcases Nat.lt_or_ge b 51191700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3170 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3171 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3172 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51191740 with h23 | h23
          · rcases Nat.lt_or_ge b 51191730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3173 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3174 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3175 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51191880 with h37 | h37
    · rcases Nat.lt_or_ge b 51191820 with h31 | h31
      · rcases Nat.lt_or_ge b 51191790 with h28 | h28
        · rcases Nat.lt_or_ge b 51191770 with h26 | h26
          · rcases Nat.lt_or_ge b 51191760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3176 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3177 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51191780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3178 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3179 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51191810 with h30 | h30
          · rcases Nat.lt_or_ge b 51191800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3180 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3181 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3182 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51191850 with h34 | h34
        · rcases Nat.lt_or_ge b 51191840 with h33 | h33
          · rcases Nat.lt_or_ge b 51191830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3183 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3184 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3185 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51191870 with h36 | h36
          · rcases Nat.lt_or_ge b 51191860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3186 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3187 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3188 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51191940 with h43 | h43
      · rcases Nat.lt_or_ge b 51191910 with h40 | h40
        · rcases Nat.lt_or_ge b 51191900 with h39 | h39
          · rcases Nat.lt_or_ge b 51191890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3189 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3190 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3191 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51191930 with h42 | h42
          · rcases Nat.lt_or_ge b 51191920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3192 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3193 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3194 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51191970 with h46 | h46
        · rcases Nat.lt_or_ge b 51191960 with h45 | h45
          · rcases Nat.lt_or_ge b 51191950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3195 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3196 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3197 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51191990 with h48 | h48
          · rcases Nat.lt_or_ge b 51191980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3198 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3199 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp05_k3200 b hb (by omega) (by omega)
