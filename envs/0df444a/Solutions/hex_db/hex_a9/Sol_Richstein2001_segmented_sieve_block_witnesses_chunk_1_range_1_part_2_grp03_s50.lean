-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s50
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-10T06:02:20.615907+00:00
-- url     : https://prove2.me/submissions/a3d3e46a-523b-4d58-b376-55ea8251f2d9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d8.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2451
import Theorems.hex_76.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2452
import Theorems.hex_25.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2453
import Theorems.hex_ea.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2454
import Theorems.hex_4d.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2455
import Theorems.hex_67.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2456
import Theorems.hex_57.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2457
import Theorems.hex_6d.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2458
import Theorems.hex_c1.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2459
import Theorems.hex_5b.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2460
import Theorems.hex_af.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2461
import Theorems.hex_84.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2462
import Theorems.hex_62.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2463
import Theorems.hex_37.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2464
import Theorems.hex_df.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2465
import Theorems.hex_66.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2466
import Theorems.hex_95.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2467
import Theorems.hex_83.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2468
import Theorems.hex_b5.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2469
import Theorems.hex_62.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2470
import Theorems.hex_5b.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2471
import Theorems.hex_31.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2472
import Theorems.hex_63.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2473
import Theorems.hex_b4.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2474
import Theorems.hex_4b.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2475
import Theorems.hex_fa.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2476
import Theorems.hex_be.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2477
import Theorems.hex_b5.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2478
import Theorems.hex_d8.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2479
import Theorems.hex_0b.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2480
import Theorems.hex_06.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2481
import Theorems.hex_dd.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2482
import Theorems.hex_d2.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2483
import Theorems.hex_d0.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2484
import Theorems.hex_24.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2485
import Theorems.hex_73.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2486
import Theorems.hex_17.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2487
import Theorems.hex_80.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2488
import Theorems.hex_f9.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2489
import Theorems.hex_75.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2490
import Theorems.hex_d1.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2491
import Theorems.hex_cb.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2492
import Theorems.hex_a3.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2493
import Theorems.hex_21.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2494
import Theorems.hex_cc.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2495
import Theorems.hex_6e.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2496
import Theorems.hex_87.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2497
import Theorems.hex_18.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2498
import Theorems.hex_24.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2499
import Theorems.hex_52.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2500

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s50` (blocks [51104500, 51105000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51104500 <= b) (hhi : b < 51105000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51104750 with h24 | h24
  · rcases Nat.lt_or_ge b 51104630 with h12 | h12
    · rcases Nat.lt_or_ge b 51104570 with h6 | h6
      · rcases Nat.lt_or_ge b 51104540 with h3 | h3
        · rcases Nat.lt_or_ge b 51104520 with h1 | h1
          · rcases Nat.lt_or_ge b 51104510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2451 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2452 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51104530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2453 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2454 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51104560 with h5 | h5
          · rcases Nat.lt_or_ge b 51104550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2455 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2456 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2457 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51104600 with h9 | h9
        · rcases Nat.lt_or_ge b 51104590 with h8 | h8
          · rcases Nat.lt_or_ge b 51104580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2458 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2459 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2460 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51104620 with h11 | h11
          · rcases Nat.lt_or_ge b 51104610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2461 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2462 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2463 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51104690 with h18 | h18
      · rcases Nat.lt_or_ge b 51104660 with h15 | h15
        · rcases Nat.lt_or_ge b 51104650 with h14 | h14
          · rcases Nat.lt_or_ge b 51104640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2464 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2465 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2466 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51104680 with h17 | h17
          · rcases Nat.lt_or_ge b 51104670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2467 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2468 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2469 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51104720 with h21 | h21
        · rcases Nat.lt_or_ge b 51104710 with h20 | h20
          · rcases Nat.lt_or_ge b 51104700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2470 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2471 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2472 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51104740 with h23 | h23
          · rcases Nat.lt_or_ge b 51104730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2473 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2474 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2475 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51104880 with h37 | h37
    · rcases Nat.lt_or_ge b 51104820 with h31 | h31
      · rcases Nat.lt_or_ge b 51104790 with h28 | h28
        · rcases Nat.lt_or_ge b 51104770 with h26 | h26
          · rcases Nat.lt_or_ge b 51104760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2476 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2477 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51104780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2478 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2479 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51104810 with h30 | h30
          · rcases Nat.lt_or_ge b 51104800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2480 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2481 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2482 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51104850 with h34 | h34
        · rcases Nat.lt_or_ge b 51104840 with h33 | h33
          · rcases Nat.lt_or_ge b 51104830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2483 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2484 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2485 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51104870 with h36 | h36
          · rcases Nat.lt_or_ge b 51104860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2486 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2487 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2488 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51104940 with h43 | h43
      · rcases Nat.lt_or_ge b 51104910 with h40 | h40
        · rcases Nat.lt_or_ge b 51104900 with h39 | h39
          · rcases Nat.lt_or_ge b 51104890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2489 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2490 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2491 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51104930 with h42 | h42
          · rcases Nat.lt_or_ge b 51104920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2492 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2493 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2494 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51104970 with h46 | h46
        · rcases Nat.lt_or_ge b 51104960 with h45 | h45
          · rcases Nat.lt_or_ge b 51104950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2495 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2496 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2497 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51104990 with h48 | h48
          · rcases Nat.lt_or_ge b 51104980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2498 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2499 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2500 b hb (by omega) (by omega)
