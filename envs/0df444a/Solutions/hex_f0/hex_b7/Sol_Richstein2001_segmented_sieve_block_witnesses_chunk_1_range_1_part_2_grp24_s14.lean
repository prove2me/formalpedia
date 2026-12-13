-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s14
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T04:20:56.718032+00:00
-- url     : https://prove2.me/submissions/271478e3-dce9-41d9-a774-78e29dbdc067

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_76.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0651
import Theorems.hex_e8.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0652
import Theorems.hex_f3.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0653
import Theorems.hex_af.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0654
import Theorems.hex_bc.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0655
import Theorems.hex_1a.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0656
import Theorems.hex_47.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0657
import Theorems.hex_97.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0658
import Theorems.hex_f4.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0659
import Theorems.hex_26.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0660
import Theorems.hex_12.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0661
import Theorems.hex_0a.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0662
import Theorems.hex_e5.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0663
import Theorems.hex_e0.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0664
import Theorems.hex_0b.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0665
import Theorems.hex_15.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0666
import Theorems.hex_2c.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0667
import Theorems.hex_03.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0668
import Theorems.hex_20.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0669
import Theorems.hex_c0.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0670
import Theorems.hex_02.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0671
import Theorems.hex_68.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0672
import Theorems.hex_63.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0673
import Theorems.hex_32.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0674
import Theorems.hex_cf.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0675
import Theorems.hex_3f.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0676
import Theorems.hex_b6.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0677
import Theorems.hex_5c.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0678
import Theorems.hex_94.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0679
import Theorems.hex_03.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0680
import Theorems.hex_c1.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0681
import Theorems.hex_0d.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0682
import Theorems.hex_ae.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0683
import Theorems.hex_29.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0684
import Theorems.hex_6d.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0685
import Theorems.hex_57.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0686
import Theorems.hex_c0.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0687
import Theorems.hex_e6.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0688
import Theorems.hex_c3.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0689
import Theorems.hex_82.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0690
import Theorems.hex_aa.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0691
import Theorems.hex_40.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0692
import Theorems.hex_a9.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0693
import Theorems.hex_c8.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0694
import Theorems.hex_8b.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0695
import Theorems.hex_d4.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0696
import Theorems.hex_5a.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0697
import Theorems.hex_e9.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0698
import Theorems.hex_ec.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0699
import Theorems.hex_dc.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0700

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s14` (blocks [51926500, 51927000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51926500 <= b) (hhi : b < 51927000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51926750 with h24 | h24
  · rcases Nat.lt_or_ge b 51926630 with h12 | h12
    · rcases Nat.lt_or_ge b 51926570 with h6 | h6
      · rcases Nat.lt_or_ge b 51926540 with h3 | h3
        · rcases Nat.lt_or_ge b 51926520 with h1 | h1
          · rcases Nat.lt_or_ge b 51926510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0651 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0652 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51926530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0653 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0654 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51926560 with h5 | h5
          · rcases Nat.lt_or_ge b 51926550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0655 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0656 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0657 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51926600 with h9 | h9
        · rcases Nat.lt_or_ge b 51926590 with h8 | h8
          · rcases Nat.lt_or_ge b 51926580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0658 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0659 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0660 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51926620 with h11 | h11
          · rcases Nat.lt_or_ge b 51926610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0661 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0662 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0663 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51926690 with h18 | h18
      · rcases Nat.lt_or_ge b 51926660 with h15 | h15
        · rcases Nat.lt_or_ge b 51926650 with h14 | h14
          · rcases Nat.lt_or_ge b 51926640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0664 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0665 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0666 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51926680 with h17 | h17
          · rcases Nat.lt_or_ge b 51926670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0667 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0668 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0669 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51926720 with h21 | h21
        · rcases Nat.lt_or_ge b 51926710 with h20 | h20
          · rcases Nat.lt_or_ge b 51926700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0670 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0671 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0672 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51926740 with h23 | h23
          · rcases Nat.lt_or_ge b 51926730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0673 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0674 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0675 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51926880 with h37 | h37
    · rcases Nat.lt_or_ge b 51926820 with h31 | h31
      · rcases Nat.lt_or_ge b 51926790 with h28 | h28
        · rcases Nat.lt_or_ge b 51926770 with h26 | h26
          · rcases Nat.lt_or_ge b 51926760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0676 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0677 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51926780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0678 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0679 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51926810 with h30 | h30
          · rcases Nat.lt_or_ge b 51926800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0680 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0681 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0682 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51926850 with h34 | h34
        · rcases Nat.lt_or_ge b 51926840 with h33 | h33
          · rcases Nat.lt_or_ge b 51926830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0683 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0684 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0685 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51926870 with h36 | h36
          · rcases Nat.lt_or_ge b 51926860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0686 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0687 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0688 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51926940 with h43 | h43
      · rcases Nat.lt_or_ge b 51926910 with h40 | h40
        · rcases Nat.lt_or_ge b 51926900 with h39 | h39
          · rcases Nat.lt_or_ge b 51926890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0689 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0690 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0691 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51926930 with h42 | h42
          · rcases Nat.lt_or_ge b 51926920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0692 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0693 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0694 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51926970 with h46 | h46
        · rcases Nat.lt_or_ge b 51926960 with h45 | h45
          · rcases Nat.lt_or_ge b 51926950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0695 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0696 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0697 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51926990 with h48 | h48
          · rcases Nat.lt_or_ge b 51926980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0698 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0699 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0700 b hb (by omega) (by omega)
