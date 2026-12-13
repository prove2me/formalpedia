-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s74
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T19:36:06.005012+00:00
-- url     : https://prove2.me/submissions/4e7210c4-f008-4574-a843-5d83642f29e1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ae.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3651
import Theorems.hex_08.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3652
import Theorems.hex_02.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3653
import Theorems.hex_8f.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3654
import Theorems.hex_6c.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3655
import Theorems.hex_6b.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3656
import Theorems.hex_5e.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3657
import Theorems.hex_6e.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3658
import Theorems.hex_11.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3659
import Theorems.hex_3f.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3660
import Theorems.hex_c7.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3661
import Theorems.hex_ef.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3662
import Theorems.hex_4b.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3663
import Theorems.hex_c5.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3664
import Theorems.hex_dd.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3665
import Theorems.hex_15.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3666
import Theorems.hex_d5.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3667
import Theorems.hex_3a.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3668
import Theorems.hex_ae.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3669
import Theorems.hex_c8.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3670
import Theorems.hex_55.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3671
import Theorems.hex_eb.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3672
import Theorems.hex_1b.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3673
import Theorems.hex_fe.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3674
import Theorems.hex_e8.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3675
import Theorems.hex_cb.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3676
import Theorems.hex_9c.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3677
import Theorems.hex_bb.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3678
import Theorems.hex_ff.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3679
import Theorems.hex_b2.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3680
import Theorems.hex_06.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3681
import Theorems.hex_2e.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3682
import Theorems.hex_73.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3683
import Theorems.hex_9a.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3684
import Theorems.hex_91.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3685
import Theorems.hex_3c.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3686
import Theorems.hex_70.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3687
import Theorems.hex_b7.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3688
import Theorems.hex_8b.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3689
import Theorems.hex_de.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3690
import Theorems.hex_d5.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3691
import Theorems.hex_25.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3692
import Theorems.hex_74.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3693
import Theorems.hex_78.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3694
import Theorems.hex_e1.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3695
import Theorems.hex_0f.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3696
import Theorems.hex_8e.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3697
import Theorems.hex_e5.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3698
import Theorems.hex_06.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3699
import Theorems.hex_4e.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3700

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s74` (blocks [51676500, 51677000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51676500 <= b) (hhi : b < 51677000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51676750 with h24 | h24
  · rcases Nat.lt_or_ge b 51676630 with h12 | h12
    · rcases Nat.lt_or_ge b 51676570 with h6 | h6
      · rcases Nat.lt_or_ge b 51676540 with h3 | h3
        · rcases Nat.lt_or_ge b 51676520 with h1 | h1
          · rcases Nat.lt_or_ge b 51676510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3651 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3652 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51676530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3653 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3654 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51676560 with h5 | h5
          · rcases Nat.lt_or_ge b 51676550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3655 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3656 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3657 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51676600 with h9 | h9
        · rcases Nat.lt_or_ge b 51676590 with h8 | h8
          · rcases Nat.lt_or_ge b 51676580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3658 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3659 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3660 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51676620 with h11 | h11
          · rcases Nat.lt_or_ge b 51676610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3661 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3662 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3663 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51676690 with h18 | h18
      · rcases Nat.lt_or_ge b 51676660 with h15 | h15
        · rcases Nat.lt_or_ge b 51676650 with h14 | h14
          · rcases Nat.lt_or_ge b 51676640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3664 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3665 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3666 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51676680 with h17 | h17
          · rcases Nat.lt_or_ge b 51676670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3667 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3668 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3669 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51676720 with h21 | h21
        · rcases Nat.lt_or_ge b 51676710 with h20 | h20
          · rcases Nat.lt_or_ge b 51676700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3670 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3671 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3672 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51676740 with h23 | h23
          · rcases Nat.lt_or_ge b 51676730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3673 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3674 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3675 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51676880 with h37 | h37
    · rcases Nat.lt_or_ge b 51676820 with h31 | h31
      · rcases Nat.lt_or_ge b 51676790 with h28 | h28
        · rcases Nat.lt_or_ge b 51676770 with h26 | h26
          · rcases Nat.lt_or_ge b 51676760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3676 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3677 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51676780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3678 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3679 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51676810 with h30 | h30
          · rcases Nat.lt_or_ge b 51676800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3680 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3681 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3682 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51676850 with h34 | h34
        · rcases Nat.lt_or_ge b 51676840 with h33 | h33
          · rcases Nat.lt_or_ge b 51676830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3683 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3684 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3685 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51676870 with h36 | h36
          · rcases Nat.lt_or_ge b 51676860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3686 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3687 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3688 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51676940 with h43 | h43
      · rcases Nat.lt_or_ge b 51676910 with h40 | h40
        · rcases Nat.lt_or_ge b 51676900 with h39 | h39
          · rcases Nat.lt_or_ge b 51676890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3689 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3690 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3691 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51676930 with h42 | h42
          · rcases Nat.lt_or_ge b 51676920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3692 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3693 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3694 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51676970 with h46 | h46
        · rcases Nat.lt_or_ge b 51676960 with h45 | h45
          · rcases Nat.lt_or_ge b 51676950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3695 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3696 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3697 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51676990 with h48 | h48
          · rcases Nat.lt_or_ge b 51676980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3698 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3699 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3700 b hb (by omega) (by omega)
