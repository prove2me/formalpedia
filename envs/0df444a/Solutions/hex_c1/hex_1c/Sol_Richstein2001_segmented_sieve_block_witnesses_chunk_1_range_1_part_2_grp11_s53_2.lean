-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_s53
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:20:18.26847+00:00
-- url     : https://prove2.me/submissions/b20a9bbb-7d21-4466-8f20-a23093810c3a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c5.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2601
import Theorems.hex_ef.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2602
import Theorems.hex_bf.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2603
import Theorems.hex_b4.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2604
import Theorems.hex_a1.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2605
import Theorems.hex_b8.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2606
import Theorems.hex_3f.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2607
import Theorems.hex_03.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2608
import Theorems.hex_b7.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2609
import Theorems.hex_af.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2610
import Theorems.hex_36.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2611
import Theorems.hex_1f.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2612
import Theorems.hex_54.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2613
import Theorems.hex_2d.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2614
import Theorems.hex_df.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2615
import Theorems.hex_64.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2616
import Theorems.hex_38.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2617
import Theorems.hex_53.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2618
import Theorems.hex_7f.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2619
import Theorems.hex_62.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2620
import Theorems.hex_7e.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2621
import Theorems.hex_8b.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2622
import Theorems.hex_9e.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2623
import Theorems.hex_f5.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2624
import Theorems.hex_3d.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2625
import Theorems.hex_64.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2626
import Theorems.hex_e7.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2627
import Theorems.hex_1f.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2628
import Theorems.hex_53.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2629
import Theorems.hex_4e.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2630
import Theorems.hex_8b.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2631
import Theorems.hex_c1.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2632
import Theorems.hex_85.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2633
import Theorems.hex_f0.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2634
import Theorems.hex_e8.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2635
import Theorems.hex_43.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2636
import Theorems.hex_b2.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2637
import Theorems.hex_8b.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2638
import Theorems.hex_6d.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2639
import Theorems.hex_7c.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2640
import Theorems.hex_77.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2641
import Theorems.hex_bd.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2642
import Theorems.hex_8d.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2643
import Theorems.hex_42.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2644
import Theorems.hex_8b.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2645
import Theorems.hex_75.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2646
import Theorems.hex_01.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2647
import Theorems.hex_73.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2648
import Theorems.hex_d1.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2649
import Theorems.hex_35.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2650

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51426000 <= b) (hhi : b < 51426500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51426250 : b < 51426250 then
    if h_51426120 : b < 51426120 then
      if h_51426060 : b < 51426060 then
        if h_51426030 : b < 51426030 then
          if h_51426010 : b < 51426010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2601 b hb (by omega) (by omega)
          else
            if h_51426020 : b < 51426020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2602 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2603 b hb (by omega) (by omega)
        else
          if h_51426040 : b < 51426040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2604 b hb (by omega) (by omega)
          else
            if h_51426050 : b < 51426050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2605 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2606 b hb (by omega) (by omega)
      else
        if h_51426090 : b < 51426090 then
          if h_51426070 : b < 51426070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2607 b hb (by omega) (by omega)
          else
            if h_51426080 : b < 51426080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2608 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2609 b hb (by omega) (by omega)
        else
          if h_51426100 : b < 51426100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2610 b hb (by omega) (by omega)
          else
            if h_51426110 : b < 51426110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2611 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2612 b hb (by omega) (by omega)
    else
      if h_51426180 : b < 51426180 then
        if h_51426150 : b < 51426150 then
          if h_51426130 : b < 51426130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2613 b hb (by omega) (by omega)
          else
            if h_51426140 : b < 51426140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2614 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2615 b hb (by omega) (by omega)
        else
          if h_51426160 : b < 51426160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2616 b hb (by omega) (by omega)
          else
            if h_51426170 : b < 51426170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2617 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2618 b hb (by omega) (by omega)
      else
        if h_51426210 : b < 51426210 then
          if h_51426190 : b < 51426190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2619 b hb (by omega) (by omega)
          else
            if h_51426200 : b < 51426200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2620 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2621 b hb (by omega) (by omega)
        else
          if h_51426230 : b < 51426230 then
            if h_51426220 : b < 51426220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2622 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2623 b hb (by omega) (by omega)
          else
            if h_51426240 : b < 51426240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2624 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2625 b hb (by omega) (by omega)
  else
    if h_51426370 : b < 51426370 then
      if h_51426310 : b < 51426310 then
        if h_51426280 : b < 51426280 then
          if h_51426260 : b < 51426260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2626 b hb (by omega) (by omega)
          else
            if h_51426270 : b < 51426270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2627 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2628 b hb (by omega) (by omega)
        else
          if h_51426290 : b < 51426290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2629 b hb (by omega) (by omega)
          else
            if h_51426300 : b < 51426300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2630 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2631 b hb (by omega) (by omega)
      else
        if h_51426340 : b < 51426340 then
          if h_51426320 : b < 51426320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2632 b hb (by omega) (by omega)
          else
            if h_51426330 : b < 51426330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2633 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2634 b hb (by omega) (by omega)
        else
          if h_51426350 : b < 51426350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2635 b hb (by omega) (by omega)
          else
            if h_51426360 : b < 51426360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2636 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2637 b hb (by omega) (by omega)
    else
      if h_51426430 : b < 51426430 then
        if h_51426400 : b < 51426400 then
          if h_51426380 : b < 51426380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2638 b hb (by omega) (by omega)
          else
            if h_51426390 : b < 51426390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2639 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2640 b hb (by omega) (by omega)
        else
          if h_51426410 : b < 51426410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2641 b hb (by omega) (by omega)
          else
            if h_51426420 : b < 51426420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2642 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2643 b hb (by omega) (by omega)
      else
        if h_51426460 : b < 51426460 then
          if h_51426440 : b < 51426440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2644 b hb (by omega) (by omega)
          else
            if h_51426450 : b < 51426450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2645 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2646 b hb (by omega) (by omega)
        else
          if h_51426480 : b < 51426480 then
            if h_51426470 : b < 51426470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2647 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2648 b hb (by omega) (by omega)
          else
            if h_51426490 : b < 51426490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2649 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp11_k2650 b hb (by omega) (by omega)
