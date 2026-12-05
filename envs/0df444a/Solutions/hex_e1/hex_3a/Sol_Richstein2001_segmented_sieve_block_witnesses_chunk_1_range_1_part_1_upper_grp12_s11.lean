-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_s11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-05T07:16:23.137903+00:00
-- url     : https://prove2.me/submissions/2a6b0196-2dd7-4319-afc4-0a0fe783cf59
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_04.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0501
import Theorems.hex_9f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0502
import Theorems.hex_90.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0503
import Theorems.hex_e0.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0504
import Theorems.hex_f5.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0505
import Theorems.hex_b7.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0506
import Theorems.hex_e2.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0507
import Theorems.hex_76.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0508
import Theorems.hex_70.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0509
import Theorems.hex_72.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0510
import Theorems.hex_82.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0511
import Theorems.hex_da.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0512
import Theorems.hex_10.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0513
import Theorems.hex_5b.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0514
import Theorems.hex_1c.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0515
import Theorems.hex_b6.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0516
import Theorems.hex_3d.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0517
import Theorems.hex_4b.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0518
import Theorems.hex_3f.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0519
import Theorems.hex_0b.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0520
import Theorems.hex_9c.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0521
import Theorems.hex_d5.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0522
import Theorems.hex_91.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0523
import Theorems.hex_dd.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0524
import Theorems.hex_e5.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0525
import Theorems.hex_e4.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0526
import Theorems.hex_f1.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0527
import Theorems.hex_0e.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0528
import Theorems.hex_0c.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0529
import Theorems.hex_56.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0530
import Theorems.hex_18.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0531
import Theorems.hex_b4.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0532
import Theorems.hex_db.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0533
import Theorems.hex_71.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0534
import Theorems.hex_9f.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0535
import Theorems.hex_36.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0536
import Theorems.hex_ef.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0537
import Theorems.hex_6a.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0538
import Theorems.hex_7d.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0539
import Theorems.hex_9a.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0540
import Theorems.hex_eb.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0541
import Theorems.hex_3c.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0542
import Theorems.hex_e1.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0543
import Theorems.hex_d0.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0544
import Theorems.hex_7b.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0545
import Theorems.hex_36.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0546
import Theorems.hex_58.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0547
import Theorems.hex_72.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0548
import Theorems.hex_5d.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0549
import Theorems.hex_85.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0550

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_s11` (blocks [50559500, 50560000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50559500 <= b) (hhi : b < 50560000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50559750 with h24 | h24
  · rcases Nat.lt_or_ge b 50559630 with h12 | h12
    · rcases Nat.lt_or_ge b 50559570 with h6 | h6
      · rcases Nat.lt_or_ge b 50559540 with h3 | h3
        · rcases Nat.lt_or_ge b 50559520 with h1 | h1
          · rcases Nat.lt_or_ge b 50559510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0501 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0502 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50559530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0503 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0504 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50559560 with h5 | h5
          · rcases Nat.lt_or_ge b 50559550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0505 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0506 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0507 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50559600 with h9 | h9
        · rcases Nat.lt_or_ge b 50559590 with h8 | h8
          · rcases Nat.lt_or_ge b 50559580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0508 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0509 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0510 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50559620 with h11 | h11
          · rcases Nat.lt_or_ge b 50559610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0511 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0512 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0513 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50559690 with h18 | h18
      · rcases Nat.lt_or_ge b 50559660 with h15 | h15
        · rcases Nat.lt_or_ge b 50559650 with h14 | h14
          · rcases Nat.lt_or_ge b 50559640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0514 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0515 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0516 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50559680 with h17 | h17
          · rcases Nat.lt_or_ge b 50559670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0517 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0518 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0519 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50559720 with h21 | h21
        · rcases Nat.lt_or_ge b 50559710 with h20 | h20
          · rcases Nat.lt_or_ge b 50559700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0520 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0521 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0522 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50559740 with h23 | h23
          · rcases Nat.lt_or_ge b 50559730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0523 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0524 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0525 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50559880 with h37 | h37
    · rcases Nat.lt_or_ge b 50559820 with h31 | h31
      · rcases Nat.lt_or_ge b 50559790 with h28 | h28
        · rcases Nat.lt_or_ge b 50559770 with h26 | h26
          · rcases Nat.lt_or_ge b 50559760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0526 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0527 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50559780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0528 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0529 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50559810 with h30 | h30
          · rcases Nat.lt_or_ge b 50559800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0530 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0531 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0532 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50559850 with h34 | h34
        · rcases Nat.lt_or_ge b 50559840 with h33 | h33
          · rcases Nat.lt_or_ge b 50559830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0533 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0534 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0535 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50559870 with h36 | h36
          · rcases Nat.lt_or_ge b 50559860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0536 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0537 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0538 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50559940 with h43 | h43
      · rcases Nat.lt_or_ge b 50559910 with h40 | h40
        · rcases Nat.lt_or_ge b 50559900 with h39 | h39
          · rcases Nat.lt_or_ge b 50559890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0539 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0540 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0541 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50559930 with h42 | h42
          · rcases Nat.lt_or_ge b 50559920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0542 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0543 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0544 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50559970 with h46 | h46
        · rcases Nat.lt_or_ge b 50559960 with h45 | h45
          · rcases Nat.lt_or_ge b 50559950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0545 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0546 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0547 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50559990 with h48 | h48
          · rcases Nat.lt_or_ge b 50559980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0548 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0549 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp12_k0550 b hb (by omega) (by omega)
