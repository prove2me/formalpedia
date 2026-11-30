-- Prove2me | solution 1 for RamareSaouter2003.prime_interval_nat_ladder_grp016
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-10T23:20:10.498982+00:00
-- url     : https://prove2.me/submissions/421ff222-6c63-4336-bd68-2204884e347f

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
  rcases Nat.lt_or_ge 60307306781 n with h2 | h2
  · -- n > 60307306781
    rcases Nat.lt_or_ge 61987555493 n with h4 | h4
    · -- n > 61987555493
      rcases Nat.lt_or_ge 62845555211 n with h6 | h6
      · -- n > 62845555211
        rcases Nat.lt_or_ge 63279099343 n with h8 | h8
        · -- n > 63279099343
          rcases Nat.lt_or_ge 63569826613 n with h10 | h10
          · -- n > 63569826613
            rcases Nat.lt_or_ge 63715702073 n with h12 | h12
            · -- n > 63715702073
              exact RamareSaouter2003.prime_interval_nat_ladder_c00800 n (by omega) (by omega)
            · -- n <= 63715702073
              exact RamareSaouter2003.prime_interval_nat_ladder_c00799 n (by omega) (by omega)
          · -- n <= 63569826613
            rcases Nat.lt_or_ge 63424292629 n with h12 | h12
            · -- n > 63424292629
              exact RamareSaouter2003.prime_interval_nat_ladder_c00798 n (by omega) (by omega)
            · -- n <= 63424292629
              exact RamareSaouter2003.prime_interval_nat_ladder_c00797 n (by omega) (by omega)
        · -- n <= 63279099343
          rcases Nat.lt_or_ge 62989731443 n with h10 | h10
          · -- n > 62989731443
            rcases Nat.lt_or_ge 63134245891 n with h12 | h12
            · -- n > 63134245891
              exact RamareSaouter2003.prime_interval_nat_ladder_c00796 n (by omega) (by omega)
            · -- n <= 63134245891
              exact RamareSaouter2003.prime_interval_nat_ladder_c00795 n (by omega) (by omega)
          · -- n <= 62989731443
            exact RamareSaouter2003.prime_interval_nat_ladder_c00794 n (by omega) (by omega)
      · -- n <= 62845555211
        rcases Nat.lt_or_ge 62415047969 n with h8 | h8
        · -- n > 62415047969
          rcases Nat.lt_or_ge 62558214353 n with h10 | h10
          · -- n > 62558214353
            rcases Nat.lt_or_ge 62701716397 n with h12 | h12
            · -- n > 62701716397
              exact RamareSaouter2003.prime_interval_nat_ladder_c00793 n (by omega) (by omega)
            · -- n <= 62701716397
              exact RamareSaouter2003.prime_interval_nat_ladder_c00792 n (by omega) (by omega)
          · -- n <= 62558214353
            exact RamareSaouter2003.prime_interval_nat_ladder_c00791 n (by omega) (by omega)
        · -- n <= 62415047969
          rcases Nat.lt_or_ge 62129719321 n with h10 | h10
          · -- n > 62129719321
            rcases Nat.lt_or_ge 62272216547 n with h12 | h12
            · -- n > 62272216547
              exact RamareSaouter2003.prime_interval_nat_ladder_c00790 n (by omega) (by omega)
            · -- n <= 62272216547
              exact RamareSaouter2003.prime_interval_nat_ladder_c00789 n (by omega) (by omega)
          · -- n <= 62129719321
            exact RamareSaouter2003.prime_interval_nat_ladder_c00788 n (by omega) (by omega)
    · -- n <= 61987555493
      rcases Nat.lt_or_ge 61141529539 n with h6 | h6
      · -- n > 61141529539
        rcases Nat.lt_or_ge 61563056497 n with h8 | h8
        · -- n > 61563056497
          rcases Nat.lt_or_ge 61704224851 n with h10 | h10
          · -- n > 61704224851
            rcases Nat.lt_or_ge 61845724267 n with h12 | h12
            · -- n > 61845724267
              exact RamareSaouter2003.prime_interval_nat_ladder_c00787 n (by omega) (by omega)
            · -- n <= 61845724267
              exact RamareSaouter2003.prime_interval_nat_ladder_c00786 n (by omega) (by omega)
          · -- n <= 61704224851
            exact RamareSaouter2003.prime_interval_nat_ladder_c00785 n (by omega) (by omega)
        · -- n <= 61563056497
          rcases Nat.lt_or_ge 61281709631 n with h10 | h10
          · -- n > 61281709631
            rcases Nat.lt_or_ge 61422218321 n with h12 | h12
            · -- n > 61422218321
              exact RamareSaouter2003.prime_interval_nat_ladder_c00784 n (by omega) (by omega)
            · -- n <= 61422218321
              exact RamareSaouter2003.prime_interval_nat_ladder_c00783 n (by omega) (by omega)
          · -- n <= 61281709631
            exact RamareSaouter2003.prime_interval_nat_ladder_c00782 n (by omega) (by omega)
      · -- n <= 61141529539
        rcases Nat.lt_or_ge 60722953321 n with h8 | h8
        · -- n > 60722953321
          rcases Nat.lt_or_ge 60862152179 n with h10 | h10
          · -- n > 60862152179
            rcases Nat.lt_or_ge 61001677309 n with h12 | h12
            · -- n > 61001677309
              exact RamareSaouter2003.prime_interval_nat_ladder_c00781 n (by omega) (by omega)
            · -- n <= 61001677309
              exact RamareSaouter2003.prime_interval_nat_ladder_c00780 n (by omega) (by omega)
          · -- n <= 60862152179
            exact RamareSaouter2003.prime_interval_nat_ladder_c00779 n (by omega) (by omega)
        · -- n <= 60722953321
          rcases Nat.lt_or_ge 60445531387 n with h10 | h10
          · -- n > 60445531387
            rcases Nat.lt_or_ge 60584079977 n with h12 | h12
            · -- n > 60584079977
              exact RamareSaouter2003.prime_interval_nat_ladder_c00778 n (by omega) (by omega)
            · -- n <= 60584079977
              exact RamareSaouter2003.prime_interval_nat_ladder_c00777 n (by omega) (by omega)
          · -- n <= 60445531387
            exact RamareSaouter2003.prime_interval_nat_ladder_c00776 n (by omega) (by omega)
  · -- n <= 60307306781
    rcases Nat.lt_or_ge 58539518113 n with h4 | h4
    · -- n > 58539518113
      rcases Nat.lt_or_ge 59348740859 n with h6 | h6
      · -- n > 59348740859
        rcases Nat.lt_or_ge 59757632657 n with h8 | h8
        · -- n > 59757632657
          rcases Nat.lt_or_ge 60031826401 n with h10 | h10
          · -- n > 60031826401
            rcases Nat.lt_or_ge 60169405343 n with h12 | h12
            · -- n > 60169405343
              exact RamareSaouter2003.prime_interval_nat_ladder_c00775 n (by omega) (by omega)
            · -- n <= 60169405343
              exact RamareSaouter2003.prime_interval_nat_ladder_c00774 n (by omega) (by omega)
          · -- n <= 60031826401
            rcases Nat.lt_or_ge 59894569057 n with h12 | h12
            · -- n > 59894569057
              exact RamareSaouter2003.prime_interval_nat_ladder_c00773 n (by omega) (by omega)
            · -- n <= 59894569057
              exact RamareSaouter2003.prime_interval_nat_ladder_c00772 n (by omega) (by omega)
        · -- n <= 59757632657
          rcases Nat.lt_or_ge 59484719269 n with h10 | h10
          · -- n > 59484719269
            rcases Nat.lt_or_ge 59621016283 n with h12 | h12
            · -- n > 59621016283
              exact RamareSaouter2003.prime_interval_nat_ladder_c00771 n (by omega) (by omega)
            · -- n <= 59621016283
              exact RamareSaouter2003.prime_interval_nat_ladder_c00770 n (by omega) (by omega)
          · -- n <= 59484719269
            exact RamareSaouter2003.prime_interval_nat_ladder_c00769 n (by omega) (by omega)
      · -- n <= 59348740859
        rcases Nat.lt_or_ge 58942709479 n with h8 | h8
        · -- n > 58942709479
          rcases Nat.lt_or_ge 59077736723 n with h10 | h10
          · -- n > 59077736723
            rcases Nat.lt_or_ge 59213080279 n with h12 | h12
            · -- n > 59213080279
              exact RamareSaouter2003.prime_interval_nat_ladder_c00768 n (by omega) (by omega)
            · -- n <= 59213080279
              exact RamareSaouter2003.prime_interval_nat_ladder_c00767 n (by omega) (by omega)
          · -- n <= 59077736723
            exact RamareSaouter2003.prime_interval_nat_ladder_c00766 n (by omega) (by omega)
        · -- n <= 58942709479
          rcases Nat.lt_or_ge 58673600957 n with h10 | h10
          · -- n > 58673600957
            rcases Nat.lt_or_ge 58807997783 n with h12 | h12
            · -- n > 58807997783
              exact RamareSaouter2003.prime_interval_nat_ladder_c00765 n (by omega) (by omega)
            · -- n <= 58807997783
              exact RamareSaouter2003.prime_interval_nat_ladder_c00764 n (by omega) (by omega)
          · -- n <= 58673600957
            exact RamareSaouter2003.prime_interval_nat_ladder_c00763 n (by omega) (by omega)
    · -- n <= 58539518113
      rcases Nat.lt_or_ge 57741574487 n with h6 | h6
      · -- n > 57741574487
        rcases Nat.lt_or_ge 58139146529 n with h8 | h8
        · -- n > 58139146529
          rcases Nat.lt_or_ge 58272291647 n with h10 | h10
          · -- n > 58272291647
            rcases Nat.lt_or_ge 58405748633 n with h12 | h12
            · -- n > 58405748633
              exact RamareSaouter2003.prime_interval_nat_ladder_c00762 n (by omega) (by omega)
            · -- n <= 58405748633
              exact RamareSaouter2003.prime_interval_nat_ladder_c00761 n (by omega) (by omega)
          · -- n <= 58272291647
            exact RamareSaouter2003.prime_interval_nat_ladder_c00760 n (by omega) (by omega)
        · -- n <= 58139146529
          rcases Nat.lt_or_ge 57873788683 n with h10 | h10
          · -- n > 57873788683
            rcases Nat.lt_or_ge 58006312453 n with h12 | h12
            · -- n > 58006312453
              exact RamareSaouter2003.prime_interval_nat_ladder_c00759 n (by omega) (by omega)
            · -- n <= 58006312453
              exact RamareSaouter2003.prime_interval_nat_ladder_c00758 n (by omega) (by omega)
          · -- n <= 57873788683
            exact RamareSaouter2003.prime_interval_nat_ladder_c00757 n (by omega) (by omega)
      · -- n <= 57741574487
        rcases Nat.lt_or_ge 57346782013 n with h8 | h8
        · -- n > 57346782013
          rcases Nat.lt_or_ge 57478071883 n with h10 | h10
          · -- n > 57478071883
            rcases Nat.lt_or_ge 57609669137 n with h12 | h12
            · -- n > 57609669137
              exact RamareSaouter2003.prime_interval_nat_ladder_c00756 n (by omega) (by omega)
            · -- n <= 57609669137
              exact RamareSaouter2003.prime_interval_nat_ladder_c00755 n (by omega) (by omega)
          · -- n <= 57478071883
            exact RamareSaouter2003.prime_interval_nat_ladder_c00754 n (by omega) (by omega)
        · -- n <= 57346782013
          rcases Nat.lt_or_ge 57085121521 n with h10 | h10
          · -- n > 57085121521
            rcases Nat.lt_or_ge 57215798851 n with h12 | h12
            · -- n > 57215798851
              exact RamareSaouter2003.prime_interval_nat_ladder_c00753 n (by omega) (by omega)
            · -- n <= 57215798851
              exact RamareSaouter2003.prime_interval_nat_ladder_c00752 n (by omega) (by omega)
          · -- n <= 57085121521
            exact RamareSaouter2003.prime_interval_nat_ladder_c00751 n (by omega) (by omega)
