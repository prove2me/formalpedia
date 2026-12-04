-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s10
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-04T00:53:09.132048+00:00
-- url     : https://prove2.me/submissions/bb4e5f04-c7ae-4435-a1c3-cdd3549f8f4f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e0.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0451
import Theorems.hex_35.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0452
import Theorems.hex_33.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0453
import Theorems.hex_70.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0454
import Theorems.hex_43.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0455
import Theorems.hex_b5.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0456
import Theorems.hex_47.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0457
import Theorems.hex_27.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0458
import Theorems.hex_83.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0459
import Theorems.hex_f3.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0460
import Theorems.hex_8b.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0461
import Theorems.hex_1a.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0462
import Theorems.hex_f2.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0463
import Theorems.hex_be.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0464
import Theorems.hex_02.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0465
import Theorems.hex_df.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0466
import Theorems.hex_43.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0467
import Theorems.hex_8f.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0468
import Theorems.hex_0b.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0469
import Theorems.hex_d4.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0470
import Theorems.hex_3e.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0471
import Theorems.hex_21.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0472
import Theorems.hex_9f.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0473
import Theorems.hex_3a.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0474
import Theorems.hex_56.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0475
import Theorems.hex_f3.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0476
import Theorems.hex_84.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0477
import Theorems.hex_38.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0478
import Theorems.hex_6a.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0479
import Theorems.hex_01.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0480
import Theorems.hex_bd.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0481
import Theorems.hex_f8.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0482
import Theorems.hex_1b.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0483
import Theorems.hex_01.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0484
import Theorems.hex_2b.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0485
import Theorems.hex_fc.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0486
import Theorems.hex_c3.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0487
import Theorems.hex_31.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0488
import Theorems.hex_72.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0489
import Theorems.hex_aa.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0490
import Theorems.hex_39.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0491
import Theorems.hex_c1.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0492
import Theorems.hex_b6.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0493
import Theorems.hex_87.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0494
import Theorems.hex_64.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0495
import Theorems.hex_65.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0496
import Theorems.hex_b2.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0497
import Theorems.hex_a1.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0498
import Theorems.hex_34.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0499
import Theorems.hex_99.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0500

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s10` (blocks [50410500, 50411000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50410500 <= b) (hhi : b < 50411000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50410750 with h24 | h24
  · rcases Nat.lt_or_ge b 50410630 with h12 | h12
    · rcases Nat.lt_or_ge b 50410570 with h6 | h6
      · rcases Nat.lt_or_ge b 50410540 with h3 | h3
        · rcases Nat.lt_or_ge b 50410520 with h1 | h1
          · rcases Nat.lt_or_ge b 50410510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0451 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0452 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50410530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0453 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0454 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50410560 with h5 | h5
          · rcases Nat.lt_or_ge b 50410550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0455 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0456 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0457 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50410600 with h9 | h9
        · rcases Nat.lt_or_ge b 50410590 with h8 | h8
          · rcases Nat.lt_or_ge b 50410580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0458 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0459 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0460 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50410620 with h11 | h11
          · rcases Nat.lt_or_ge b 50410610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0461 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0462 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0463 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50410690 with h18 | h18
      · rcases Nat.lt_or_ge b 50410660 with h15 | h15
        · rcases Nat.lt_or_ge b 50410650 with h14 | h14
          · rcases Nat.lt_or_ge b 50410640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0464 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0465 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0466 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50410680 with h17 | h17
          · rcases Nat.lt_or_ge b 50410670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0467 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0468 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0469 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50410720 with h21 | h21
        · rcases Nat.lt_or_ge b 50410710 with h20 | h20
          · rcases Nat.lt_or_ge b 50410700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0470 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0471 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0472 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50410740 with h23 | h23
          · rcases Nat.lt_or_ge b 50410730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0473 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0474 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0475 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50410880 with h37 | h37
    · rcases Nat.lt_or_ge b 50410820 with h31 | h31
      · rcases Nat.lt_or_ge b 50410790 with h28 | h28
        · rcases Nat.lt_or_ge b 50410770 with h26 | h26
          · rcases Nat.lt_or_ge b 50410760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0476 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0477 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50410780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0478 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0479 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50410810 with h30 | h30
          · rcases Nat.lt_or_ge b 50410800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0480 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0481 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0482 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50410850 with h34 | h34
        · rcases Nat.lt_or_ge b 50410840 with h33 | h33
          · rcases Nat.lt_or_ge b 50410830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0483 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0484 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0485 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50410870 with h36 | h36
          · rcases Nat.lt_or_ge b 50410860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0486 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0487 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0488 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50410940 with h43 | h43
      · rcases Nat.lt_or_ge b 50410910 with h40 | h40
        · rcases Nat.lt_or_ge b 50410900 with h39 | h39
          · rcases Nat.lt_or_ge b 50410890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0489 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0490 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0491 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50410930 with h42 | h42
          · rcases Nat.lt_or_ge b 50410920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0492 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0493 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0494 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50410970 with h46 | h46
        · rcases Nat.lt_or_ge b 50410960 with h45 | h45
          · rcases Nat.lt_or_ge b 50410950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0495 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0496 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0497 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50410990 with h48 | h48
          · rcases Nat.lt_or_ge b 50410980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0498 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0499 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0500 b hb (by omega) (by omega)
