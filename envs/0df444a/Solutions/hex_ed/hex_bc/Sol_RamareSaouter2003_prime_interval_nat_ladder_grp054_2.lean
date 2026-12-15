-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp054
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:08.238814+00:00
-- url     : https://prove2.me/submissions/fda573da-5d59-4a63-87b8-375bed372b46

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_12.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02651
import Theorems.hex_1e.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02652
import Theorems.hex_67.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02653
import Theorems.hex_74.hex_31.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02654
import Theorems.hex_e7.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02655
import Theorems.hex_18.hex_57.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02656
import Theorems.hex_62.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02657
import Theorems.hex_93.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02658
import Theorems.hex_41.hex_2a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02659
import Theorems.hex_70.hex_fb.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02660
import Theorems.hex_2d.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02661
import Theorems.hex_7f.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02662
import Theorems.hex_56.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02663
import Theorems.hex_e5.hex_88.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02664
import Theorems.hex_99.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02665
import Theorems.hex_cd.hex_d9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02666
import Theorems.hex_63.hex_af.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02667
import Theorems.hex_a7.hex_63.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02668
import Theorems.hex_ae.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02669
import Theorems.hex_c4.hex_b3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02670
import Theorems.hex_a1.hex_27.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02671
import Theorems.hex_13.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02672
import Theorems.hex_06.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02673
import Theorems.hex_22.hex_8c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02674
import Theorems.hex_62.hex_2e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02675
import Theorems.hex_79.hex_b5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02676
import Theorems.hex_30.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02677
import Theorems.hex_5c.hex_87.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02678
import Theorems.hex_ed.hex_53.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02679
import Theorems.hex_09.hex_38.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02680
import Theorems.hex_87.hex_0e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02681
import Theorems.hex_29.hex_73.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02682
import Theorems.hex_a4.hex_ab.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02683
import Theorems.hex_b2.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02684
import Theorems.hex_dd.hex_26.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02685
import Theorems.hex_66.hex_bc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02686
import Theorems.hex_43.hex_20.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02687
import Theorems.hex_26.hex_89.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02688
import Theorems.hex_4b.hex_6b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02689
import Theorems.hex_6d.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02690
import Theorems.hex_f9.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02691
import Theorems.hex_7a.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02692
import Theorems.hex_4c.hex_91.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02693
import Theorems.hex_e9.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02694
import Theorems.hex_16.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02695
import Theorems.hex_5b.hex_f3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02696
import Theorems.hex_d6.hex_d3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02697
import Theorems.hex_7a.hex_7b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02698
import Theorems.hex_1c.hex_db.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02699
import Theorems.hex_cb.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02700

theorem solution (n : Nat)
    (hn : 6388603926769 < n) (hupper : n <= 7228992803521) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_6795820172137 : n ≤ 6795820172137 then
    if h_6580928962859 : n ≤ 6580928962859 then
      if h_6484053409129 : n ≤ 6484053409129 then
        if h_6436151728271 : n ≤ 6436151728271 then
          if h_6404414035861 : n ≤ 6404414035861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02651 n (by omega) (by omega)
          else
            if h_6420263270633 : n ≤ 6420263270633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02652 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02653 n (by omega) (by omega)
        else
          if h_6452079505691 : n ≤ 6452079505691 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02654 n (by omega) (by omega)
          else
            if h_6468046700077 : n ≤ 6468046700077 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02655 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02656 n (by omega) (by omega)
      else
        if h_6532311602867 : n ≤ 6532311602867 then
          if h_6500099730529 : n ≤ 6500099730529 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02657 n (by omega) (by omega)
          else
            if h_6516185762371 : n ≤ 6516185762371 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02658 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02659 n (by omega) (by omega)
        else
          if h_6548477350609 : n ≤ 6548477350609 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02660 n (by omega) (by omega)
          else
            if h_6564683104297 : n ≤ 6564683104297 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02661 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02662 n (by omega) (by omega)
    else
      if h_6679251894013 : n ≤ 6679251894013 then
        if h_6629908162139 : n ≤ 6629908162139 then
          if h_6597215025641 : n ≤ 6597215025641 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02663 n (by omega) (by omega)
          else
            if h_6613541392193 : n ≤ 6613541392193 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02664 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02665 n (by omega) (by omega)
        else
          if h_6646315435597 : n ≤ 6646315435597 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02666 n (by omega) (by omega)
          else
            if h_6662763312721 : n ≤ 6662763312721 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02667 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02668 n (by omega) (by omega)
      else
        if h_6728962871321 : n ≤ 6728962871321 then
          if h_6695781280147 : n ≤ 6695781280147 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02669 n (by omega) (by omega)
          else
            if h_6712351572191 : n ≤ 6712351572191 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02670 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02671 n (by omega) (by omega)
        else
          if h_6762308897009 : n ≤ 6762308897009 then
            if h_6745615279037 : n ≤ 6745615279037 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02672 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02673 n (by omega) (by omega)
          else
            if h_6779043827321 : n ≤ 6779043827321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02674 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02675 n (by omega) (by omega)
  else
    if h_7000404205499 : n ≤ 7000404205499 then
      if h_6897353703733 : n ≤ 6897353703733 then
        if h_6846398720027 : n ≤ 6846398720027 then
          if h_6812638034021 : n ≤ 6812638034021 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02676 n (by omega) (by omega)
          else
            if h_6829497515579 : n ≤ 6829497515579 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02677 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02678 n (by omega) (by omega)
        else
          if h_6863341750493 : n ≤ 6863341750493 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02679 n (by omega) (by omega)
          else
            if h_6880326710443 : n ≤ 6880326710443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02680 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02681 n (by omega) (by omega)
      else
        if h_6948687924487 : n ≤ 6948687924487 then
          if h_6914422834351 : n ≤ 6914422834351 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02682 n (by omega) (by omega)
          else
            if h_6931534206481 : n ≤ 6931534206481 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02683 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02684 n (by omega) (by omega)
        else
          if h_6965884093711 : n ≤ 6965884093711 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02685 n (by omega) (by omega)
          else
            if h_6983122818953 : n ≤ 6983122818953 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02686 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02687 n (by omega) (by omega)
    else
      if h_7104994342489 : n ≤ 7104994342489 then
        if h_7052505389953 : n ≤ 7052505389953 then
          if h_7017728358911 : n ≤ 7017728358911 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02688 n (by omega) (by omega)
          else
            if h_7035095385013 : n ≤ 7035095385013 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02689 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02690 n (by omega) (by omega)
        else
          if h_7069958480027 : n ≤ 7069958480027 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02691 n (by omega) (by omega)
          else
            if h_7087454761909 : n ≤ 7087454761909 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02692 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02693 n (by omega) (by omega)
      else
        if h_7157873949041 : n ≤ 7157873949041 then
          if h_7122577328833 : n ≤ 7122577328833 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c02694 n (by omega) (by omega)
          else
            if h_7140203828437 : n ≤ 7140203828437 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02695 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02696 n (by omega) (by omega)
        else
          if h_7193345485037 : n ≤ 7193345485037 then
            if h_7175587798513 : n ≤ 7175587798513 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02697 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02698 n (by omega) (by omega)
          else
            if h_7211147117113 : n ≤ 7211147117113 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c02699 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c02700 n (by omega) (by omega)
