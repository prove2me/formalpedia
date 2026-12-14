-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:49:31.184419+00:00
-- url     : https://prove2.me/submissions/afe8be69-3145-48d7-b011-e52b1ea09c39

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_7f.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0151
import Theorems.hex_a7.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0152
import Theorems.hex_fc.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0153
import Theorems.hex_a2.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0154
import Theorems.hex_20.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0155
import Theorems.hex_5a.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0156
import Theorems.hex_f2.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0157
import Theorems.hex_17.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0158
import Theorems.hex_78.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0159
import Theorems.hex_4e.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0160
import Theorems.hex_75.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0161
import Theorems.hex_70.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0162
import Theorems.hex_1d.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0163
import Theorems.hex_8c.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0164
import Theorems.hex_b1.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0165
import Theorems.hex_c6.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0166
import Theorems.hex_73.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0167
import Theorems.hex_2a.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0168
import Theorems.hex_1c.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0169
import Theorems.hex_f4.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0170
import Theorems.hex_09.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0171
import Theorems.hex_ad.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0172
import Theorems.hex_2b.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0173
import Theorems.hex_ce.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0174
import Theorems.hex_d4.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0175
import Theorems.hex_21.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0176
import Theorems.hex_7d.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0177
import Theorems.hex_ee.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0178
import Theorems.hex_9f.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0179
import Theorems.hex_52.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0180
import Theorems.hex_0f.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0181
import Theorems.hex_b7.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0182
import Theorems.hex_6d.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0183
import Theorems.hex_a1.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0184
import Theorems.hex_fa.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0185
import Theorems.hex_d7.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0186
import Theorems.hex_43.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0187
import Theorems.hex_b6.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0188
import Theorems.hex_32.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0189
import Theorems.hex_6b.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0190
import Theorems.hex_01.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0191
import Theorems.hex_d2.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0192
import Theorems.hex_e2.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0193
import Theorems.hex_cc.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0194
import Theorems.hex_d5.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0195
import Theorems.hex_60.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0196
import Theorems.hex_1b.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0197
import Theorems.hex_f6.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0198
import Theorems.hex_29.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0199
import Theorems.hex_45.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0200

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51001500 <= b) (hhi : b < 51002000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51001750 : b < 51001750 then
    if h_51001620 : b < 51001620 then
      if h_51001560 : b < 51001560 then
        if h_51001530 : b < 51001530 then
          if h_51001510 : b < 51001510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0151 b hb (by omega) (by omega)
          else
            if h_51001520 : b < 51001520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0152 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0153 b hb (by omega) (by omega)
        else
          if h_51001540 : b < 51001540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0154 b hb (by omega) (by omega)
          else
            if h_51001550 : b < 51001550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0155 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0156 b hb (by omega) (by omega)
      else
        if h_51001590 : b < 51001590 then
          if h_51001570 : b < 51001570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0157 b hb (by omega) (by omega)
          else
            if h_51001580 : b < 51001580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0158 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0159 b hb (by omega) (by omega)
        else
          if h_51001600 : b < 51001600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0160 b hb (by omega) (by omega)
          else
            if h_51001610 : b < 51001610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0161 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0162 b hb (by omega) (by omega)
    else
      if h_51001680 : b < 51001680 then
        if h_51001650 : b < 51001650 then
          if h_51001630 : b < 51001630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0163 b hb (by omega) (by omega)
          else
            if h_51001640 : b < 51001640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0164 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0165 b hb (by omega) (by omega)
        else
          if h_51001660 : b < 51001660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0166 b hb (by omega) (by omega)
          else
            if h_51001670 : b < 51001670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0167 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0168 b hb (by omega) (by omega)
      else
        if h_51001710 : b < 51001710 then
          if h_51001690 : b < 51001690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0169 b hb (by omega) (by omega)
          else
            if h_51001700 : b < 51001700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0170 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0171 b hb (by omega) (by omega)
        else
          if h_51001730 : b < 51001730 then
            if h_51001720 : b < 51001720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0172 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0173 b hb (by omega) (by omega)
          else
            if h_51001740 : b < 51001740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0174 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0175 b hb (by omega) (by omega)
  else
    if h_51001870 : b < 51001870 then
      if h_51001810 : b < 51001810 then
        if h_51001780 : b < 51001780 then
          if h_51001760 : b < 51001760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0176 b hb (by omega) (by omega)
          else
            if h_51001770 : b < 51001770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0177 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0178 b hb (by omega) (by omega)
        else
          if h_51001790 : b < 51001790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0179 b hb (by omega) (by omega)
          else
            if h_51001800 : b < 51001800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0180 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0181 b hb (by omega) (by omega)
      else
        if h_51001840 : b < 51001840 then
          if h_51001820 : b < 51001820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0182 b hb (by omega) (by omega)
          else
            if h_51001830 : b < 51001830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0183 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0184 b hb (by omega) (by omega)
        else
          if h_51001850 : b < 51001850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0185 b hb (by omega) (by omega)
          else
            if h_51001860 : b < 51001860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0186 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0187 b hb (by omega) (by omega)
    else
      if h_51001930 : b < 51001930 then
        if h_51001900 : b < 51001900 then
          if h_51001880 : b < 51001880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0188 b hb (by omega) (by omega)
          else
            if h_51001890 : b < 51001890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0189 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0190 b hb (by omega) (by omega)
        else
          if h_51001910 : b < 51001910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0191 b hb (by omega) (by omega)
          else
            if h_51001920 : b < 51001920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0192 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0193 b hb (by omega) (by omega)
      else
        if h_51001960 : b < 51001960 then
          if h_51001940 : b < 51001940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0194 b hb (by omega) (by omega)
          else
            if h_51001950 : b < 51001950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0195 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0196 b hb (by omega) (by omega)
        else
          if h_51001980 : b < 51001980 then
            if h_51001970 : b < 51001970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0197 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0198 b hb (by omega) (by omega)
          else
            if h_51001990 : b < 51001990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0199 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0200 b hb (by omega) (by omega)
