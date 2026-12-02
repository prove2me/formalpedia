-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s24
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-01T23:07:02.661331+00:00
-- url     : https://prove2.me/submissions/199a3186-4017-4c91-821f-5302fccaebc2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b3.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1151
import Theorems.hex_13.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1152
import Theorems.hex_c1.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1153
import Theorems.hex_06.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1154
import Theorems.hex_d5.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1155
import Theorems.hex_5b.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1156
import Theorems.hex_b2.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1157
import Theorems.hex_13.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1158
import Theorems.hex_fc.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1159
import Theorems.hex_7b.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1160
import Theorems.hex_86.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1161
import Theorems.hex_db.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1162
import Theorems.hex_61.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1163
import Theorems.hex_ec.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1164
import Theorems.hex_3e.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1165
import Theorems.hex_77.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1166
import Theorems.hex_89.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1167
import Theorems.hex_51.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1168
import Theorems.hex_87.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1169
import Theorems.hex_53.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1170
import Theorems.hex_23.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1171
import Theorems.hex_d6.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1172
import Theorems.hex_5d.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1173
import Theorems.hex_c5.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1174
import Theorems.hex_71.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1175
import Theorems.hex_25.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1176
import Theorems.hex_81.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1177
import Theorems.hex_77.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1178
import Theorems.hex_62.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1179
import Theorems.hex_0a.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1180
import Theorems.hex_9c.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1181
import Theorems.hex_d0.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1182
import Theorems.hex_a7.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1183
import Theorems.hex_02.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1184
import Theorems.hex_90.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1185
import Theorems.hex_ae.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1186
import Theorems.hex_2c.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1187
import Theorems.hex_f6.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1188
import Theorems.hex_c3.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1189
import Theorems.hex_c5.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1190
import Theorems.hex_68.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1191
import Theorems.hex_90.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1192
import Theorems.hex_9d.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1193
import Theorems.hex_61.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1194
import Theorems.hex_8f.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1195
import Theorems.hex_53.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1196
import Theorems.hex_3a.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1197
import Theorems.hex_6c.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1198
import Theorems.hex_cd.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1199
import Theorems.hex_00.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s24` (blocks [50170000, 50170500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50170000 <= b) (hhi : b < 50170500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50170250 with h24 | h24
  · rcases Nat.lt_or_ge b 50170130 with h12 | h12
    · rcases Nat.lt_or_ge b 50170070 with h6 | h6
      · rcases Nat.lt_or_ge b 50170040 with h3 | h3
        · rcases Nat.lt_or_ge b 50170020 with h1 | h1
          · rcases Nat.lt_or_ge b 50170010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1151 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1152 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50170030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1153 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1154 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50170060 with h5 | h5
          · rcases Nat.lt_or_ge b 50170050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1155 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1156 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1157 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50170100 with h9 | h9
        · rcases Nat.lt_or_ge b 50170090 with h8 | h8
          · rcases Nat.lt_or_ge b 50170080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1158 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1159 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1160 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50170120 with h11 | h11
          · rcases Nat.lt_or_ge b 50170110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1161 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1162 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1163 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50170190 with h18 | h18
      · rcases Nat.lt_or_ge b 50170160 with h15 | h15
        · rcases Nat.lt_or_ge b 50170150 with h14 | h14
          · rcases Nat.lt_or_ge b 50170140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1164 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1165 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1166 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50170180 with h17 | h17
          · rcases Nat.lt_or_ge b 50170170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1167 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1168 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1169 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50170220 with h21 | h21
        · rcases Nat.lt_or_ge b 50170210 with h20 | h20
          · rcases Nat.lt_or_ge b 50170200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1170 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1171 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1172 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50170240 with h23 | h23
          · rcases Nat.lt_or_ge b 50170230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1173 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1174 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1175 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50170380 with h37 | h37
    · rcases Nat.lt_or_ge b 50170320 with h31 | h31
      · rcases Nat.lt_or_ge b 50170290 with h28 | h28
        · rcases Nat.lt_or_ge b 50170270 with h26 | h26
          · rcases Nat.lt_or_ge b 50170260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1176 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1177 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50170280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1178 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1179 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50170310 with h30 | h30
          · rcases Nat.lt_or_ge b 50170300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1180 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1181 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1182 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50170350 with h34 | h34
        · rcases Nat.lt_or_ge b 50170340 with h33 | h33
          · rcases Nat.lt_or_ge b 50170330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1183 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1184 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1185 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50170370 with h36 | h36
          · rcases Nat.lt_or_ge b 50170360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1186 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1187 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1188 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50170440 with h43 | h43
      · rcases Nat.lt_or_ge b 50170410 with h40 | h40
        · rcases Nat.lt_or_ge b 50170400 with h39 | h39
          · rcases Nat.lt_or_ge b 50170390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1189 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1190 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1191 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50170430 with h42 | h42
          · rcases Nat.lt_or_ge b 50170420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1192 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1193 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1194 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50170470 with h46 | h46
        · rcases Nat.lt_or_ge b 50170460 with h45 | h45
          · rcases Nat.lt_or_ge b 50170450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1195 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1196 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1197 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50170490 with h48 | h48
          · rcases Nat.lt_or_ge b 50170480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1198 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1199 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k1200 b hb (by omega) (by omega)
