-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp016
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:14:46.617785+00:00
-- url     : https://prove2.me/submissions/90ebec32-db65-4c3e-83cd-d46b45b7a42f

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_4d.hex_7f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00751
import Theorems.hex_bb.hex_3d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00752
import Theorems.hex_ac.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00753
import Theorems.hex_9c.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00754
import Theorems.hex_a6.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00755
import Theorems.hex_be.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00756
import Theorems.hex_ad.hex_b1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00757
import Theorems.hex_5d.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00758
import Theorems.hex_13.hex_6c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00759
import Theorems.hex_4b.hex_68.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00760
import Theorems.hex_e0.hex_c2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00761
import Theorems.hex_48.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00762
import Theorems.hex_aa.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00763
import Theorems.hex_b5.hex_b8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00764
import Theorems.hex_e4.hex_4d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00765
import Theorems.hex_13.hex_9b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00766
import Theorems.hex_1b.hex_00.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00767
import Theorems.hex_2f.hex_45.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00768
import Theorems.hex_7c.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00769
import Theorems.hex_27.hex_70.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00770
import Theorems.hex_a7.hex_39.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00771
import Theorems.hex_ef.hex_2f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00772
import Theorems.hex_69.hex_fc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00773
import Theorems.hex_ba.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00774
import Theorems.hex_b0.hex_52.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00775
import Theorems.hex_71.hex_96.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00776
import Theorems.hex_79.hex_c4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00777
import Theorems.hex_ae.hex_29.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00778
import Theorems.hex_43.hex_f5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00779
import Theorems.hex_de.hex_83.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00780
import Theorems.hex_54.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00781
import Theorems.hex_4c.hex_3e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00782
import Theorems.hex_ee.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00783
import Theorems.hex_f5.hex_f4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00784
import Theorems.hex_18.hex_a7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00785
import Theorems.hex_9c.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00786
import Theorems.hex_6a.hex_c9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00787
import Theorems.hex_a7.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00788
import Theorems.hex_8e.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00789
import Theorems.hex_7f.hex_d0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00790
import Theorems.hex_14.hex_be.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00791
import Theorems.hex_ab.hex_35.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00792
import Theorems.hex_3a.hex_c3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00793
import Theorems.hex_4a.hex_b4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00794
import Theorems.hex_5a.hex_a5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00795
import Theorems.hex_1d.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00796
import Theorems.hex_76.hex_7d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00797
import Theorems.hex_de.hex_8d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00798
import Theorems.hex_0f.hex_5c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00799
import Theorems.hex_05.hex_44.Thm_RamareSaouter2003_prime_interval_nat_ladder_c00800

theorem solution (n : Nat)
    (hn : 56954749447 < n) (hupper : n <= 63861919811) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_60307306781 : n ≤ 60307306781 then
    if h_58539518113 : n ≤ 58539518113 then
      if h_57741574487 : n ≤ 57741574487 then
        if h_57346782013 : n ≤ 57346782013 then
          if h_57085121521 : n ≤ 57085121521 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00751 n (by omega) (by omega)
          else
            if h_57215798851 : n ≤ 57215798851 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00752 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00753 n (by omega) (by omega)
        else
          if h_57478071883 : n ≤ 57478071883 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00754 n (by omega) (by omega)
          else
            if h_57609669137 : n ≤ 57609669137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00755 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00756 n (by omega) (by omega)
      else
        if h_58139146529 : n ≤ 58139146529 then
          if h_57873788683 : n ≤ 57873788683 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00757 n (by omega) (by omega)
          else
            if h_58006312453 : n ≤ 58006312453 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00758 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00759 n (by omega) (by omega)
        else
          if h_58272291647 : n ≤ 58272291647 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00760 n (by omega) (by omega)
          else
            if h_58405748633 : n ≤ 58405748633 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00761 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00762 n (by omega) (by omega)
    else
      if h_59348740859 : n ≤ 59348740859 then
        if h_58942709479 : n ≤ 58942709479 then
          if h_58673600957 : n ≤ 58673600957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00763 n (by omega) (by omega)
          else
            if h_58807997783 : n ≤ 58807997783 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00764 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00765 n (by omega) (by omega)
        else
          if h_59077736723 : n ≤ 59077736723 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00766 n (by omega) (by omega)
          else
            if h_59213080279 : n ≤ 59213080279 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00767 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00768 n (by omega) (by omega)
      else
        if h_59757632657 : n ≤ 59757632657 then
          if h_59484719269 : n ≤ 59484719269 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00769 n (by omega) (by omega)
          else
            if h_59621016283 : n ≤ 59621016283 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00770 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00771 n (by omega) (by omega)
        else
          if h_60031826401 : n ≤ 60031826401 then
            if h_59894569057 : n ≤ 59894569057 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00772 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00773 n (by omega) (by omega)
          else
            if h_60169405343 : n ≤ 60169405343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00774 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00775 n (by omega) (by omega)
  else
    if h_61987555493 : n ≤ 61987555493 then
      if h_61141529539 : n ≤ 61141529539 then
        if h_60722953321 : n ≤ 60722953321 then
          if h_60445531387 : n ≤ 60445531387 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00776 n (by omega) (by omega)
          else
            if h_60584079977 : n ≤ 60584079977 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00777 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00778 n (by omega) (by omega)
        else
          if h_60862152179 : n ≤ 60862152179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00779 n (by omega) (by omega)
          else
            if h_61001677309 : n ≤ 61001677309 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00780 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00781 n (by omega) (by omega)
      else
        if h_61563056497 : n ≤ 61563056497 then
          if h_61281709631 : n ≤ 61281709631 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00782 n (by omega) (by omega)
          else
            if h_61422218321 : n ≤ 61422218321 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00783 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00784 n (by omega) (by omega)
        else
          if h_61704224851 : n ≤ 61704224851 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00785 n (by omega) (by omega)
          else
            if h_61845724267 : n ≤ 61845724267 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00786 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00787 n (by omega) (by omega)
    else
      if h_62845555211 : n ≤ 62845555211 then
        if h_62415047969 : n ≤ 62415047969 then
          if h_62129719321 : n ≤ 62129719321 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00788 n (by omega) (by omega)
          else
            if h_62272216547 : n ≤ 62272216547 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00789 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00790 n (by omega) (by omega)
        else
          if h_62558214353 : n ≤ 62558214353 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00791 n (by omega) (by omega)
          else
            if h_62701716397 : n ≤ 62701716397 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00792 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00793 n (by omega) (by omega)
      else
        if h_63279099343 : n ≤ 63279099343 then
          if h_62989731443 : n ≤ 62989731443 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c00794 n (by omega) (by omega)
          else
            if h_63134245891 : n ≤ 63134245891 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00795 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00796 n (by omega) (by omega)
        else
          if h_63569826613 : n ≤ 63569826613 then
            if h_63424292629 : n ≤ 63424292629 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00797 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00798 n (by omega) (by omega)
          else
            if h_63715702073 : n ≤ 63715702073 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c00799 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c00800 n (by omega) (by omega)
