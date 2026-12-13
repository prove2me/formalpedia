-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s67
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T19:06:37.836467+00:00
-- url     : https://prove2.me/submissions/7610f7d1-cf79-4056-8187-2cb7509ceb27

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_69.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3301
import Theorems.hex_e4.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3302
import Theorems.hex_f1.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3303
import Theorems.hex_9c.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3304
import Theorems.hex_21.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3305
import Theorems.hex_31.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3306
import Theorems.hex_05.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3307
import Theorems.hex_9b.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3308
import Theorems.hex_df.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3309
import Theorems.hex_2d.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3310
import Theorems.hex_92.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3311
import Theorems.hex_5a.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3312
import Theorems.hex_e2.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3313
import Theorems.hex_88.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3314
import Theorems.hex_11.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3315
import Theorems.hex_70.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3316
import Theorems.hex_42.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3317
import Theorems.hex_21.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3318
import Theorems.hex_1c.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3319
import Theorems.hex_c5.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3320
import Theorems.hex_a6.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3321
import Theorems.hex_29.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3322
import Theorems.hex_cf.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3323
import Theorems.hex_cd.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3324
import Theorems.hex_8c.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3325
import Theorems.hex_a8.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3326
import Theorems.hex_eb.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3327
import Theorems.hex_31.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3328
import Theorems.hex_58.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3329
import Theorems.hex_27.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3330
import Theorems.hex_1b.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3331
import Theorems.hex_83.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3332
import Theorems.hex_79.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3333
import Theorems.hex_4b.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3334
import Theorems.hex_19.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3335
import Theorems.hex_49.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3336
import Theorems.hex_50.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3337
import Theorems.hex_be.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3338
import Theorems.hex_9d.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3339
import Theorems.hex_3b.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3340
import Theorems.hex_0c.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3341
import Theorems.hex_9f.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3342
import Theorems.hex_cf.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3343
import Theorems.hex_eb.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3344
import Theorems.hex_31.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3345
import Theorems.hex_f5.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3346
import Theorems.hex_7a.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3347
import Theorems.hex_3e.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3348
import Theorems.hex_96.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3349
import Theorems.hex_28.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3350

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s67` (blocks [51673000, 51673500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51673000 <= b) (hhi : b < 51673500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51673250 with h24 | h24
  · rcases Nat.lt_or_ge b 51673130 with h12 | h12
    · rcases Nat.lt_or_ge b 51673070 with h6 | h6
      · rcases Nat.lt_or_ge b 51673040 with h3 | h3
        · rcases Nat.lt_or_ge b 51673020 with h1 | h1
          · rcases Nat.lt_or_ge b 51673010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3301 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3302 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51673030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3303 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3304 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51673060 with h5 | h5
          · rcases Nat.lt_or_ge b 51673050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3305 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3306 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3307 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51673100 with h9 | h9
        · rcases Nat.lt_or_ge b 51673090 with h8 | h8
          · rcases Nat.lt_or_ge b 51673080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3308 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3309 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3310 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51673120 with h11 | h11
          · rcases Nat.lt_or_ge b 51673110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3311 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3312 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3313 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51673190 with h18 | h18
      · rcases Nat.lt_or_ge b 51673160 with h15 | h15
        · rcases Nat.lt_or_ge b 51673150 with h14 | h14
          · rcases Nat.lt_or_ge b 51673140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3314 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3315 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3316 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51673180 with h17 | h17
          · rcases Nat.lt_or_ge b 51673170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3317 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3318 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3319 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51673220 with h21 | h21
        · rcases Nat.lt_or_ge b 51673210 with h20 | h20
          · rcases Nat.lt_or_ge b 51673200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3320 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3321 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3322 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51673240 with h23 | h23
          · rcases Nat.lt_or_ge b 51673230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3323 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3324 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3325 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51673380 with h37 | h37
    · rcases Nat.lt_or_ge b 51673320 with h31 | h31
      · rcases Nat.lt_or_ge b 51673290 with h28 | h28
        · rcases Nat.lt_or_ge b 51673270 with h26 | h26
          · rcases Nat.lt_or_ge b 51673260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3326 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3327 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51673280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3328 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3329 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51673310 with h30 | h30
          · rcases Nat.lt_or_ge b 51673300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3330 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3331 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3332 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51673350 with h34 | h34
        · rcases Nat.lt_or_ge b 51673340 with h33 | h33
          · rcases Nat.lt_or_ge b 51673330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3333 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3334 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3335 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51673370 with h36 | h36
          · rcases Nat.lt_or_ge b 51673360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3336 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3337 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3338 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51673440 with h43 | h43
      · rcases Nat.lt_or_ge b 51673410 with h40 | h40
        · rcases Nat.lt_or_ge b 51673400 with h39 | h39
          · rcases Nat.lt_or_ge b 51673390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3339 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3340 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3341 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51673430 with h42 | h42
          · rcases Nat.lt_or_ge b 51673420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3342 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3343 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3344 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51673470 with h46 | h46
        · rcases Nat.lt_or_ge b 51673460 with h45 | h45
          · rcases Nat.lt_or_ge b 51673450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3345 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3346 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3347 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51673490 with h48 | h48
          · rcases Nat.lt_or_ge b 51673480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3348 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3349 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3350 b hb (by omega) (by omega)
