-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s72
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-07T04:08:13.80798+00:00
-- url     : https://prove2.me/submissions/903159fb-2534-40b0-81bd-53cf38e8a22a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ed.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3551
import Theorems.hex_cc.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3552
import Theorems.hex_f6.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3553
import Theorems.hex_45.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3554
import Theorems.hex_db.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3555
import Theorems.hex_e3.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3556
import Theorems.hex_81.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3557
import Theorems.hex_43.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3558
import Theorems.hex_fe.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3559
import Theorems.hex_cb.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3560
import Theorems.hex_c5.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3561
import Theorems.hex_ed.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3562
import Theorems.hex_30.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3563
import Theorems.hex_47.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3564
import Theorems.hex_be.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3565
import Theorems.hex_20.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3566
import Theorems.hex_39.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3567
import Theorems.hex_45.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3568
import Theorems.hex_63.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3569
import Theorems.hex_2f.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3570
import Theorems.hex_28.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3571
import Theorems.hex_73.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3572
import Theorems.hex_89.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3573
import Theorems.hex_04.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3574
import Theorems.hex_37.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3575
import Theorems.hex_18.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3576
import Theorems.hex_2a.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3577
import Theorems.hex_7b.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3578
import Theorems.hex_7b.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3579
import Theorems.hex_41.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3580
import Theorems.hex_09.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3581
import Theorems.hex_c5.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3582
import Theorems.hex_be.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3583
import Theorems.hex_b8.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3584
import Theorems.hex_2b.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3585
import Theorems.hex_43.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3586
import Theorems.hex_8a.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3587
import Theorems.hex_cd.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3588
import Theorems.hex_95.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3589
import Theorems.hex_0e.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3590
import Theorems.hex_6b.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3591
import Theorems.hex_56.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3592
import Theorems.hex_97.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3593
import Theorems.hex_c3.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3594
import Theorems.hex_a0.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3595
import Theorems.hex_1c.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3596
import Theorems.hex_79.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3597
import Theorems.hex_5c.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3598
import Theorems.hex_38.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3599
import Theorems.hex_d0.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_s72` (blocks [50986000, 50986500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50986000 <= b) (hhi : b < 50986500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50986250 with h24 | h24
  · rcases Nat.lt_or_ge b 50986130 with h12 | h12
    · rcases Nat.lt_or_ge b 50986070 with h6 | h6
      · rcases Nat.lt_or_ge b 50986040 with h3 | h3
        · rcases Nat.lt_or_ge b 50986020 with h1 | h1
          · rcases Nat.lt_or_ge b 50986010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3551 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3552 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50986030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3553 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3554 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50986060 with h5 | h5
          · rcases Nat.lt_or_ge b 50986050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3555 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3556 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3557 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50986100 with h9 | h9
        · rcases Nat.lt_or_ge b 50986090 with h8 | h8
          · rcases Nat.lt_or_ge b 50986080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3558 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3559 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3560 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50986120 with h11 | h11
          · rcases Nat.lt_or_ge b 50986110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3561 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3562 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3563 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50986190 with h18 | h18
      · rcases Nat.lt_or_ge b 50986160 with h15 | h15
        · rcases Nat.lt_or_ge b 50986150 with h14 | h14
          · rcases Nat.lt_or_ge b 50986140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3564 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3565 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3566 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50986180 with h17 | h17
          · rcases Nat.lt_or_ge b 50986170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3567 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3568 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3569 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50986220 with h21 | h21
        · rcases Nat.lt_or_ge b 50986210 with h20 | h20
          · rcases Nat.lt_or_ge b 50986200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3570 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3571 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3572 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50986240 with h23 | h23
          · rcases Nat.lt_or_ge b 50986230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3573 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3574 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3575 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50986380 with h37 | h37
    · rcases Nat.lt_or_ge b 50986320 with h31 | h31
      · rcases Nat.lt_or_ge b 50986290 with h28 | h28
        · rcases Nat.lt_or_ge b 50986270 with h26 | h26
          · rcases Nat.lt_or_ge b 50986260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3576 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3577 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50986280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3578 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3579 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50986310 with h30 | h30
          · rcases Nat.lt_or_ge b 50986300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3580 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3581 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3582 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50986350 with h34 | h34
        · rcases Nat.lt_or_ge b 50986340 with h33 | h33
          · rcases Nat.lt_or_ge b 50986330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3583 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3584 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3585 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50986370 with h36 | h36
          · rcases Nat.lt_or_ge b 50986360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3586 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3587 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3588 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50986440 with h43 | h43
      · rcases Nat.lt_or_ge b 50986410 with h40 | h40
        · rcases Nat.lt_or_ge b 50986400 with h39 | h39
          · rcases Nat.lt_or_ge b 50986390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3589 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3590 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3591 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50986430 with h42 | h42
          · rcases Nat.lt_or_ge b 50986420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3592 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3593 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3594 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50986470 with h46 | h46
        · rcases Nat.lt_or_ge b 50986460 with h45 | h45
          · rcases Nat.lt_or_ge b 50986450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3595 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3596 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3597 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50986490 with h48 | h48
          · rcases Nat.lt_or_ge b 50986480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3598 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3599 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp20_k3600 b hb (by omega) (by omega)
