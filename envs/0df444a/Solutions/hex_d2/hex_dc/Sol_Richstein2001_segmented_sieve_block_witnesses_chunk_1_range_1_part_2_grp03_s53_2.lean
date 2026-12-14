-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s53
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:55:17.95051+00:00
-- url     : https://prove2.me/submissions/49cde049-11f9-4b2e-a071-29587ddf1e3f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e1.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2601
import Theorems.hex_86.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2602
import Theorems.hex_27.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2603
import Theorems.hex_01.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2604
import Theorems.hex_f0.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2605
import Theorems.hex_11.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2606
import Theorems.hex_99.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2607
import Theorems.hex_59.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2608
import Theorems.hex_c4.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2609
import Theorems.hex_50.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2610
import Theorems.hex_c6.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2611
import Theorems.hex_6d.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2612
import Theorems.hex_60.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2613
import Theorems.hex_37.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2614
import Theorems.hex_88.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2615
import Theorems.hex_81.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2616
import Theorems.hex_3f.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2617
import Theorems.hex_6f.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2618
import Theorems.hex_2c.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2619
import Theorems.hex_63.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2620
import Theorems.hex_d5.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2621
import Theorems.hex_46.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2622
import Theorems.hex_a2.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2623
import Theorems.hex_d2.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2624
import Theorems.hex_57.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2625
import Theorems.hex_28.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2626
import Theorems.hex_7a.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2627
import Theorems.hex_e6.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2628
import Theorems.hex_64.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2629
import Theorems.hex_a6.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2630
import Theorems.hex_ff.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2631
import Theorems.hex_ee.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2632
import Theorems.hex_29.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2633
import Theorems.hex_cd.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2634
import Theorems.hex_86.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2635
import Theorems.hex_53.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2636
import Theorems.hex_6a.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2637
import Theorems.hex_d1.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2638
import Theorems.hex_17.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2639
import Theorems.hex_bf.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2640
import Theorems.hex_bd.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2641
import Theorems.hex_d4.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2642
import Theorems.hex_d1.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2643
import Theorems.hex_9e.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2644
import Theorems.hex_eb.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2645
import Theorems.hex_73.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2646
import Theorems.hex_b7.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2647
import Theorems.hex_80.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2648
import Theorems.hex_6c.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2649
import Theorems.hex_ca.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2650

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51106000 <= b) (hhi : b < 51106500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51106250 : b < 51106250 then
    if h_51106120 : b < 51106120 then
      if h_51106060 : b < 51106060 then
        if h_51106030 : b < 51106030 then
          if h_51106010 : b < 51106010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2601 b hb (by omega) (by omega)
          else
            if h_51106020 : b < 51106020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2602 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2603 b hb (by omega) (by omega)
        else
          if h_51106040 : b < 51106040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2604 b hb (by omega) (by omega)
          else
            if h_51106050 : b < 51106050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2605 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2606 b hb (by omega) (by omega)
      else
        if h_51106090 : b < 51106090 then
          if h_51106070 : b < 51106070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2607 b hb (by omega) (by omega)
          else
            if h_51106080 : b < 51106080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2608 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2609 b hb (by omega) (by omega)
        else
          if h_51106100 : b < 51106100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2610 b hb (by omega) (by omega)
          else
            if h_51106110 : b < 51106110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2611 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2612 b hb (by omega) (by omega)
    else
      if h_51106180 : b < 51106180 then
        if h_51106150 : b < 51106150 then
          if h_51106130 : b < 51106130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2613 b hb (by omega) (by omega)
          else
            if h_51106140 : b < 51106140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2614 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2615 b hb (by omega) (by omega)
        else
          if h_51106160 : b < 51106160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2616 b hb (by omega) (by omega)
          else
            if h_51106170 : b < 51106170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2617 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2618 b hb (by omega) (by omega)
      else
        if h_51106210 : b < 51106210 then
          if h_51106190 : b < 51106190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2619 b hb (by omega) (by omega)
          else
            if h_51106200 : b < 51106200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2620 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2621 b hb (by omega) (by omega)
        else
          if h_51106230 : b < 51106230 then
            if h_51106220 : b < 51106220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2622 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2623 b hb (by omega) (by omega)
          else
            if h_51106240 : b < 51106240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2624 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2625 b hb (by omega) (by omega)
  else
    if h_51106370 : b < 51106370 then
      if h_51106310 : b < 51106310 then
        if h_51106280 : b < 51106280 then
          if h_51106260 : b < 51106260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2626 b hb (by omega) (by omega)
          else
            if h_51106270 : b < 51106270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2627 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2628 b hb (by omega) (by omega)
        else
          if h_51106290 : b < 51106290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2629 b hb (by omega) (by omega)
          else
            if h_51106300 : b < 51106300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2630 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2631 b hb (by omega) (by omega)
      else
        if h_51106340 : b < 51106340 then
          if h_51106320 : b < 51106320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2632 b hb (by omega) (by omega)
          else
            if h_51106330 : b < 51106330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2633 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2634 b hb (by omega) (by omega)
        else
          if h_51106350 : b < 51106350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2635 b hb (by omega) (by omega)
          else
            if h_51106360 : b < 51106360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2636 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2637 b hb (by omega) (by omega)
    else
      if h_51106430 : b < 51106430 then
        if h_51106400 : b < 51106400 then
          if h_51106380 : b < 51106380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2638 b hb (by omega) (by omega)
          else
            if h_51106390 : b < 51106390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2639 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2640 b hb (by omega) (by omega)
        else
          if h_51106410 : b < 51106410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2641 b hb (by omega) (by omega)
          else
            if h_51106420 : b < 51106420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2642 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2643 b hb (by omega) (by omega)
      else
        if h_51106460 : b < 51106460 then
          if h_51106440 : b < 51106440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2644 b hb (by omega) (by omega)
          else
            if h_51106450 : b < 51106450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2645 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2646 b hb (by omega) (by omega)
        else
          if h_51106480 : b < 51106480 then
            if h_51106470 : b < 51106470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2647 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2648 b hb (by omega) (by omega)
          else
            if h_51106490 : b < 51106490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2649 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k2650 b hb (by omega) (by omega)
