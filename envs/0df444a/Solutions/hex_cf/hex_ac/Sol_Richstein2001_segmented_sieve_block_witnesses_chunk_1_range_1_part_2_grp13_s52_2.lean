-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_s52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:26:39.606685+00:00
-- url     : https://prove2.me/submissions/ab6846a6-a427-444f-afd8-4596969e9bb1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_53.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2551
import Theorems.hex_9e.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2552
import Theorems.hex_9e.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2553
import Theorems.hex_67.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2554
import Theorems.hex_3d.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2555
import Theorems.hex_68.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2556
import Theorems.hex_1b.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2557
import Theorems.hex_d1.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2558
import Theorems.hex_a6.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2559
import Theorems.hex_a1.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2560
import Theorems.hex_23.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2561
import Theorems.hex_73.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2562
import Theorems.hex_ad.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2563
import Theorems.hex_ce.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2564
import Theorems.hex_3a.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2565
import Theorems.hex_34.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2566
import Theorems.hex_b0.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2567
import Theorems.hex_5d.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2568
import Theorems.hex_d6.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2569
import Theorems.hex_f2.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2570
import Theorems.hex_f6.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2571
import Theorems.hex_9d.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2572
import Theorems.hex_b8.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2573
import Theorems.hex_4b.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2574
import Theorems.hex_20.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2575
import Theorems.hex_df.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2576
import Theorems.hex_60.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2577
import Theorems.hex_d8.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2578
import Theorems.hex_4f.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2579
import Theorems.hex_c7.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2580
import Theorems.hex_b8.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2581
import Theorems.hex_41.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2582
import Theorems.hex_90.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2583
import Theorems.hex_fe.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2584
import Theorems.hex_7e.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2585
import Theorems.hex_13.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2586
import Theorems.hex_e3.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2587
import Theorems.hex_e6.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2588
import Theorems.hex_11.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2589
import Theorems.hex_5c.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2590
import Theorems.hex_34.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2591
import Theorems.hex_0b.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2592
import Theorems.hex_af.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2593
import Theorems.hex_28.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2594
import Theorems.hex_d2.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2595
import Theorems.hex_d4.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2596
import Theorems.hex_01.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2597
import Theorems.hex_97.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2598
import Theorems.hex_8e.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2599
import Theorems.hex_ce.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51505500 <= b) (hhi : b < 51506000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51505750 : b < 51505750 then
    if h_51505620 : b < 51505620 then
      if h_51505560 : b < 51505560 then
        if h_51505530 : b < 51505530 then
          if h_51505510 : b < 51505510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2551 b hb (by omega) (by omega)
          else
            if h_51505520 : b < 51505520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2553 b hb (by omega) (by omega)
        else
          if h_51505540 : b < 51505540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2554 b hb (by omega) (by omega)
          else
            if h_51505550 : b < 51505550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2556 b hb (by omega) (by omega)
      else
        if h_51505590 : b < 51505590 then
          if h_51505570 : b < 51505570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2557 b hb (by omega) (by omega)
          else
            if h_51505580 : b < 51505580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2559 b hb (by omega) (by omega)
        else
          if h_51505600 : b < 51505600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2560 b hb (by omega) (by omega)
          else
            if h_51505610 : b < 51505610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2562 b hb (by omega) (by omega)
    else
      if h_51505680 : b < 51505680 then
        if h_51505650 : b < 51505650 then
          if h_51505630 : b < 51505630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2563 b hb (by omega) (by omega)
          else
            if h_51505640 : b < 51505640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2565 b hb (by omega) (by omega)
        else
          if h_51505660 : b < 51505660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2566 b hb (by omega) (by omega)
          else
            if h_51505670 : b < 51505670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2568 b hb (by omega) (by omega)
      else
        if h_51505710 : b < 51505710 then
          if h_51505690 : b < 51505690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2569 b hb (by omega) (by omega)
          else
            if h_51505700 : b < 51505700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2571 b hb (by omega) (by omega)
        else
          if h_51505730 : b < 51505730 then
            if h_51505720 : b < 51505720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2573 b hb (by omega) (by omega)
          else
            if h_51505740 : b < 51505740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2575 b hb (by omega) (by omega)
  else
    if h_51505870 : b < 51505870 then
      if h_51505810 : b < 51505810 then
        if h_51505780 : b < 51505780 then
          if h_51505760 : b < 51505760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2576 b hb (by omega) (by omega)
          else
            if h_51505770 : b < 51505770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2578 b hb (by omega) (by omega)
        else
          if h_51505790 : b < 51505790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2579 b hb (by omega) (by omega)
          else
            if h_51505800 : b < 51505800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2581 b hb (by omega) (by omega)
      else
        if h_51505840 : b < 51505840 then
          if h_51505820 : b < 51505820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2582 b hb (by omega) (by omega)
          else
            if h_51505830 : b < 51505830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2584 b hb (by omega) (by omega)
        else
          if h_51505850 : b < 51505850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2585 b hb (by omega) (by omega)
          else
            if h_51505860 : b < 51505860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2587 b hb (by omega) (by omega)
    else
      if h_51505930 : b < 51505930 then
        if h_51505900 : b < 51505900 then
          if h_51505880 : b < 51505880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2588 b hb (by omega) (by omega)
          else
            if h_51505890 : b < 51505890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2590 b hb (by omega) (by omega)
        else
          if h_51505910 : b < 51505910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2591 b hb (by omega) (by omega)
          else
            if h_51505920 : b < 51505920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2593 b hb (by omega) (by omega)
      else
        if h_51505960 : b < 51505960 then
          if h_51505940 : b < 51505940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2594 b hb (by omega) (by omega)
          else
            if h_51505950 : b < 51505950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2596 b hb (by omega) (by omega)
        else
          if h_51505980 : b < 51505980 then
            if h_51505970 : b < 51505970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2598 b hb (by omega) (by omega)
          else
            if h_51505990 : b < 51505990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k2600 b hb (by omega) (by omega)
