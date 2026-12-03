-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_s06
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-02T22:41:05.097192+00:00
-- url     : https://prove2.me/submissions/ccb102c3-5eac-44e3-ab19-a34caee197f2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9f.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0251
import Theorems.hex_4c.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0252
import Theorems.hex_bc.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0253
import Theorems.hex_45.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0254
import Theorems.hex_2b.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0255
import Theorems.hex_65.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0256
import Theorems.hex_93.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0257
import Theorems.hex_26.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0258
import Theorems.hex_30.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0259
import Theorems.hex_2c.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0260
import Theorems.hex_f8.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0261
import Theorems.hex_a5.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0262
import Theorems.hex_87.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0263
import Theorems.hex_af.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0264
import Theorems.hex_4f.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0265
import Theorems.hex_7b.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0266
import Theorems.hex_b9.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0267
import Theorems.hex_ca.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0268
import Theorems.hex_1f.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0269
import Theorems.hex_06.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0270
import Theorems.hex_36.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0271
import Theorems.hex_87.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0272
import Theorems.hex_f0.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0273
import Theorems.hex_9e.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0274
import Theorems.hex_26.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0275
import Theorems.hex_0a.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0276
import Theorems.hex_d9.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0277
import Theorems.hex_ad.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0278
import Theorems.hex_85.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0279
import Theorems.hex_c9.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0280
import Theorems.hex_7b.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0281
import Theorems.hex_78.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0282
import Theorems.hex_db.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0283
import Theorems.hex_fe.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0284
import Theorems.hex_bb.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0285
import Theorems.hex_bf.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0286
import Theorems.hex_08.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0287
import Theorems.hex_d1.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0288
import Theorems.hex_f0.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0289
import Theorems.hex_4f.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0290
import Theorems.hex_0a.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0291
import Theorems.hex_7a.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0292
import Theorems.hex_98.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0293
import Theorems.hex_72.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0294
import Theorems.hex_1f.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0295
import Theorems.hex_10.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0296
import Theorems.hex_46.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0297
import Theorems.hex_e3.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0298
import Theorems.hex_85.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0299
import Theorems.hex_fe.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0300

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_s06` (blocks [50260000, 50260500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50260000 <= b) (hhi : b < 50260500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50260250 with h24 | h24
  · rcases Nat.lt_or_ge b 50260130 with h12 | h12
    · rcases Nat.lt_or_ge b 50260070 with h6 | h6
      · rcases Nat.lt_or_ge b 50260040 with h3 | h3
        · rcases Nat.lt_or_ge b 50260020 with h1 | h1
          · rcases Nat.lt_or_ge b 50260010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0251 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0252 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50260030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0253 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0254 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50260060 with h5 | h5
          · rcases Nat.lt_or_ge b 50260050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0255 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0256 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0257 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50260100 with h9 | h9
        · rcases Nat.lt_or_ge b 50260090 with h8 | h8
          · rcases Nat.lt_or_ge b 50260080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0258 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0259 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0260 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50260120 with h11 | h11
          · rcases Nat.lt_or_ge b 50260110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0261 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0262 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0263 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50260190 with h18 | h18
      · rcases Nat.lt_or_ge b 50260160 with h15 | h15
        · rcases Nat.lt_or_ge b 50260150 with h14 | h14
          · rcases Nat.lt_or_ge b 50260140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0264 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0265 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0266 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50260180 with h17 | h17
          · rcases Nat.lt_or_ge b 50260170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0267 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0268 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0269 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50260220 with h21 | h21
        · rcases Nat.lt_or_ge b 50260210 with h20 | h20
          · rcases Nat.lt_or_ge b 50260200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0270 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0271 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0272 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50260240 with h23 | h23
          · rcases Nat.lt_or_ge b 50260230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0273 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0274 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0275 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50260380 with h37 | h37
    · rcases Nat.lt_or_ge b 50260320 with h31 | h31
      · rcases Nat.lt_or_ge b 50260290 with h28 | h28
        · rcases Nat.lt_or_ge b 50260270 with h26 | h26
          · rcases Nat.lt_or_ge b 50260260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0276 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0277 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50260280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0278 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0279 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50260310 with h30 | h30
          · rcases Nat.lt_or_ge b 50260300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0280 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0281 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0282 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50260350 with h34 | h34
        · rcases Nat.lt_or_ge b 50260340 with h33 | h33
          · rcases Nat.lt_or_ge b 50260330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0283 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0284 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0285 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50260370 with h36 | h36
          · rcases Nat.lt_or_ge b 50260360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0286 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0287 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0288 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50260440 with h43 | h43
      · rcases Nat.lt_or_ge b 50260410 with h40 | h40
        · rcases Nat.lt_or_ge b 50260400 with h39 | h39
          · rcases Nat.lt_or_ge b 50260390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0289 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0290 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0291 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50260430 with h42 | h42
          · rcases Nat.lt_or_ge b 50260420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0292 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0293 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0294 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50260470 with h46 | h46
        · rcases Nat.lt_or_ge b 50260460 with h45 | h45
          · rcases Nat.lt_or_ge b 50260450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0295 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0296 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0297 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50260490 with h48 | h48
          · rcases Nat.lt_or_ge b 50260480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0298 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0299 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp06_k0300 b hb (by omega) (by omega)
