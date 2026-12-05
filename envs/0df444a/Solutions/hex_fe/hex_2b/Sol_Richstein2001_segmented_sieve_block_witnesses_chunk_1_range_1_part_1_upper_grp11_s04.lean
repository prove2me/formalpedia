-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s04
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-05T05:33:22.865561+00:00
-- url     : https://prove2.me/submissions/1e5221a9-6067-4d91-8167-b6bab3f87ce5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4a.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0151
import Theorems.hex_2f.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0152
import Theorems.hex_e9.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0153
import Theorems.hex_76.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0154
import Theorems.hex_9b.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0155
import Theorems.hex_ba.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0156
import Theorems.hex_71.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0157
import Theorems.hex_2e.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0158
import Theorems.hex_16.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0159
import Theorems.hex_71.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0160
import Theorems.hex_92.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0161
import Theorems.hex_2b.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0162
import Theorems.hex_ca.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0163
import Theorems.hex_9e.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0164
import Theorems.hex_2e.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0165
import Theorems.hex_28.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0166
import Theorems.hex_4e.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0167
import Theorems.hex_4c.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0168
import Theorems.hex_bf.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0169
import Theorems.hex_33.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0170
import Theorems.hex_af.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0171
import Theorems.hex_83.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0172
import Theorems.hex_57.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0173
import Theorems.hex_11.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0174
import Theorems.hex_dc.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0175
import Theorems.hex_2e.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0176
import Theorems.hex_4b.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0177
import Theorems.hex_83.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0178
import Theorems.hex_31.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0179
import Theorems.hex_04.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0180
import Theorems.hex_d7.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0181
import Theorems.hex_6f.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0182
import Theorems.hex_0c.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0183
import Theorems.hex_e1.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0184
import Theorems.hex_42.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0185
import Theorems.hex_49.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0186
import Theorems.hex_62.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0187
import Theorems.hex_b2.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0188
import Theorems.hex_d8.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0189
import Theorems.hex_3c.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0190
import Theorems.hex_28.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0191
import Theorems.hex_43.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0192
import Theorems.hex_27.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0193
import Theorems.hex_50.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0194
import Theorems.hex_ed.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0195
import Theorems.hex_74.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0196
import Theorems.hex_0c.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0197
import Theorems.hex_e2.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0198
import Theorems.hex_b1.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0199
import Theorems.hex_41.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s04` (blocks [50506500, 50507000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50506500 <= b) (hhi : b < 50507000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50506750 with h24 | h24
  · rcases Nat.lt_or_ge b 50506630 with h12 | h12
    · rcases Nat.lt_or_ge b 50506570 with h6 | h6
      · rcases Nat.lt_or_ge b 50506540 with h3 | h3
        · rcases Nat.lt_or_ge b 50506520 with h1 | h1
          · rcases Nat.lt_or_ge b 50506510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0151 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0152 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50506530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0153 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0154 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50506560 with h5 | h5
          · rcases Nat.lt_or_ge b 50506550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0155 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0156 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0157 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50506600 with h9 | h9
        · rcases Nat.lt_or_ge b 50506590 with h8 | h8
          · rcases Nat.lt_or_ge b 50506580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0158 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0159 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0160 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50506620 with h11 | h11
          · rcases Nat.lt_or_ge b 50506610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0161 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0162 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0163 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50506690 with h18 | h18
      · rcases Nat.lt_or_ge b 50506660 with h15 | h15
        · rcases Nat.lt_or_ge b 50506650 with h14 | h14
          · rcases Nat.lt_or_ge b 50506640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0164 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0165 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0166 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50506680 with h17 | h17
          · rcases Nat.lt_or_ge b 50506670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0167 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0168 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0169 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50506720 with h21 | h21
        · rcases Nat.lt_or_ge b 50506710 with h20 | h20
          · rcases Nat.lt_or_ge b 50506700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0170 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0171 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0172 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50506740 with h23 | h23
          · rcases Nat.lt_or_ge b 50506730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0173 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0174 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0175 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50506880 with h37 | h37
    · rcases Nat.lt_or_ge b 50506820 with h31 | h31
      · rcases Nat.lt_or_ge b 50506790 with h28 | h28
        · rcases Nat.lt_or_ge b 50506770 with h26 | h26
          · rcases Nat.lt_or_ge b 50506760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0176 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0177 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50506780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0178 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0179 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50506810 with h30 | h30
          · rcases Nat.lt_or_ge b 50506800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0180 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0181 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0182 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50506850 with h34 | h34
        · rcases Nat.lt_or_ge b 50506840 with h33 | h33
          · rcases Nat.lt_or_ge b 50506830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0183 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0184 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0185 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50506870 with h36 | h36
          · rcases Nat.lt_or_ge b 50506860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0186 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0187 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0188 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50506940 with h43 | h43
      · rcases Nat.lt_or_ge b 50506910 with h40 | h40
        · rcases Nat.lt_or_ge b 50506900 with h39 | h39
          · rcases Nat.lt_or_ge b 50506890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0189 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0190 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0191 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50506930 with h42 | h42
          · rcases Nat.lt_or_ge b 50506920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0192 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0193 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0194 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50506970 with h46 | h46
        · rcases Nat.lt_or_ge b 50506960 with h45 | h45
          · rcases Nat.lt_or_ge b 50506950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0195 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0196 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0197 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50506990 with h48 | h48
          · rcases Nat.lt_or_ge b 50506980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0198 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0199 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k0200 b hb (by omega) (by omega)
