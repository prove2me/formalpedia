-- Prove2me | solution 4 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_s72
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-01T01:54:09.819836+00:00
-- url     : https://prove2.me/submissions/a5984034-a5db-43bb-b130-4ad5411dc860

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_22.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3551
import Theorems.hex_8d.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3552
import Theorems.hex_1e.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3553
import Theorems.hex_1e.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3554
import Theorems.hex_c5.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3555
import Theorems.hex_44.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3556
import Theorems.hex_38.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3557
import Theorems.hex_9f.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3558
import Theorems.hex_6e.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3559
import Theorems.hex_29.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3560
import Theorems.hex_ae.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3561
import Theorems.hex_ff.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3562
import Theorems.hex_97.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3563
import Theorems.hex_c5.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3564
import Theorems.hex_b2.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3565
import Theorems.hex_e5.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3566
import Theorems.hex_ec.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3567
import Theorems.hex_71.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3568
import Theorems.hex_85.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3569
import Theorems.hex_54.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3570
import Theorems.hex_3e.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3571
import Theorems.hex_c7.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3572
import Theorems.hex_cb.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3573
import Theorems.hex_83.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3574
import Theorems.hex_79.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3575
import Theorems.hex_28.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3576
import Theorems.hex_8c.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3577
import Theorems.hex_ce.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3578
import Theorems.hex_ab.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3579
import Theorems.hex_4d.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3580
import Theorems.hex_25.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3581
import Theorems.hex_31.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3582
import Theorems.hex_04.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3583
import Theorems.hex_ae.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3584
import Theorems.hex_f8.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3585
import Theorems.hex_3f.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3586
import Theorems.hex_b0.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3587
import Theorems.hex_6e.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3588
import Theorems.hex_9a.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3589
import Theorems.hex_b3.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3590
import Theorems.hex_ad.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3591
import Theorems.hex_75.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3592
import Theorems.hex_7f.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3593
import Theorems.hex_1b.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3594
import Theorems.hex_67.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3595
import Theorems.hex_b4.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3596
import Theorems.hex_22.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3597
import Theorems.hex_f0.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3598
import Theorems.hex_3d.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3599
import Theorems.hex_de.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_s72` (blocks [50095000, 50095500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50095000 <= b) (hhi : b < 50095500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50095250 with h24 | h24
  · rcases Nat.lt_or_ge b 50095130 with h12 | h12
    · rcases Nat.lt_or_ge b 50095070 with h6 | h6
      · rcases Nat.lt_or_ge b 50095040 with h3 | h3
        · rcases Nat.lt_or_ge b 50095020 with h1 | h1
          · rcases Nat.lt_or_ge b 50095010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3551 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3552 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50095030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3553 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3554 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50095060 with h5 | h5
          · rcases Nat.lt_or_ge b 50095050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3555 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3556 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3557 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50095100 with h9 | h9
        · rcases Nat.lt_or_ge b 50095090 with h8 | h8
          · rcases Nat.lt_or_ge b 50095080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3558 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3559 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3560 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50095120 with h11 | h11
          · rcases Nat.lt_or_ge b 50095110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3561 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3562 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3563 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50095190 with h18 | h18
      · rcases Nat.lt_or_ge b 50095160 with h15 | h15
        · rcases Nat.lt_or_ge b 50095150 with h14 | h14
          · rcases Nat.lt_or_ge b 50095140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3564 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3565 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3566 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50095180 with h17 | h17
          · rcases Nat.lt_or_ge b 50095170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3567 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3568 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3569 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50095220 with h21 | h21
        · rcases Nat.lt_or_ge b 50095210 with h20 | h20
          · rcases Nat.lt_or_ge b 50095200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3570 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3571 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3572 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50095240 with h23 | h23
          · rcases Nat.lt_or_ge b 50095230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3573 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3574 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3575 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50095380 with h37 | h37
    · rcases Nat.lt_or_ge b 50095320 with h31 | h31
      · rcases Nat.lt_or_ge b 50095290 with h28 | h28
        · rcases Nat.lt_or_ge b 50095270 with h26 | h26
          · rcases Nat.lt_or_ge b 50095260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3576 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3577 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50095280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3578 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3579 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50095310 with h30 | h30
          · rcases Nat.lt_or_ge b 50095300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3580 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3581 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3582 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50095350 with h34 | h34
        · rcases Nat.lt_or_ge b 50095340 with h33 | h33
          · rcases Nat.lt_or_ge b 50095330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3583 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3584 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3585 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50095370 with h36 | h36
          · rcases Nat.lt_or_ge b 50095360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3586 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3587 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3588 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50095440 with h43 | h43
      · rcases Nat.lt_or_ge b 50095410 with h40 | h40
        · rcases Nat.lt_or_ge b 50095400 with h39 | h39
          · rcases Nat.lt_or_ge b 50095390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3589 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3590 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3591 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50095430 with h42 | h42
          · rcases Nat.lt_or_ge b 50095420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3592 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3593 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3594 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50095470 with h46 | h46
        · rcases Nat.lt_or_ge b 50095460 with h45 | h45
          · rcases Nat.lt_or_ge b 50095450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3595 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3596 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3597 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50095490 with h48 | h48
          · rcases Nat.lt_or_ge b 50095480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3598 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3599 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k3600 b hb (by omega) (by omega)
