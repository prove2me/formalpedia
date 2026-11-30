-- Prove2me | solution 1 for Brocard.berndt_galway_group_017
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-13T22:58:37.511162+00:00
-- url     : https://prove2.me/submissions/233e29ee-d21a-447c-9123-f35137f50908

import Mathlib.Data.Nat.Factorial.Basic
import Theorems.hex_fa.hex_88.Thm_Brocard_berndt_galway_chunk_0745
import Theorems.hex_ec.hex_f7.Thm_Brocard_berndt_galway_chunk_0746
import Theorems.hex_f3.hex_a1.Thm_Brocard_berndt_galway_chunk_0747
import Theorems.hex_ee.hex_36.Thm_Brocard_berndt_galway_chunk_0748
import Theorems.hex_8b.hex_9d.Thm_Brocard_berndt_galway_chunk_0749
import Theorems.hex_d4.hex_a1.Thm_Brocard_berndt_galway_chunk_0750
import Theorems.hex_11.hex_bf.Thm_Brocard_berndt_galway_chunk_0751
import Theorems.hex_f2.hex_35.Thm_Brocard_berndt_galway_chunk_0752
import Theorems.hex_49.hex_72.Thm_Brocard_berndt_galway_chunk_0753
import Theorems.hex_93.hex_98.Thm_Brocard_berndt_galway_chunk_0754
import Theorems.hex_d5.hex_b8.Thm_Brocard_berndt_galway_chunk_0755
import Theorems.hex_0f.hex_9a.Thm_Brocard_berndt_galway_chunk_0756
import Theorems.hex_df.hex_b4.Thm_Brocard_berndt_galway_chunk_0757
import Theorems.hex_75.hex_23.Thm_Brocard_berndt_galway_chunk_0758
import Theorems.hex_d3.hex_f7.Thm_Brocard_berndt_galway_chunk_0759
import Theorems.hex_d0.hex_02.Thm_Brocard_berndt_galway_chunk_0760
import Theorems.hex_ad.hex_d6.Thm_Brocard_berndt_galway_chunk_0761
import Theorems.hex_d9.hex_26.Thm_Brocard_berndt_galway_chunk_0762
import Theorems.hex_b7.hex_4c.Thm_Brocard_berndt_galway_chunk_0763
import Theorems.hex_d5.hex_74.Thm_Brocard_berndt_galway_chunk_0764
import Theorems.hex_2d.hex_90.Thm_Brocard_berndt_galway_chunk_0765
import Theorems.hex_61.hex_23.Thm_Brocard_berndt_galway_chunk_0766
import Theorems.hex_7e.hex_b1.Thm_Brocard_berndt_galway_chunk_0767
import Theorems.hex_80.hex_6f.Thm_Brocard_berndt_galway_chunk_0768
import Theorems.hex_ba.hex_d4.Thm_Brocard_berndt_galway_chunk_0769
import Theorems.hex_14.hex_fd.Thm_Brocard_berndt_galway_chunk_0770
import Theorems.hex_07.hex_f8.Thm_Brocard_berndt_galway_chunk_0771
import Theorems.hex_49.hex_53.Thm_Brocard_berndt_galway_chunk_0772
import Theorems.hex_8c.hex_a6.Thm_Brocard_berndt_galway_chunk_0773
import Theorems.hex_55.hex_fc.Thm_Brocard_berndt_galway_chunk_0774
import Theorems.hex_f5.hex_e0.Thm_Brocard_berndt_galway_chunk_0775
import Theorems.hex_f7.hex_3a.Thm_Brocard_berndt_galway_chunk_0776
import Theorems.hex_6a.hex_8f.Thm_Brocard_berndt_galway_chunk_0777
import Theorems.hex_5c.hex_b1.Thm_Brocard_berndt_galway_chunk_0778
import Theorems.hex_bb.hex_75.Thm_Brocard_berndt_galway_chunk_0779
import Theorems.hex_cf.hex_87.Thm_Brocard_berndt_galway_chunk_0780
import Theorems.hex_5f.hex_1c.Thm_Brocard_berndt_galway_chunk_0781
import Theorems.hex_04.hex_34.Thm_Brocard_berndt_galway_chunk_0782
import Theorems.hex_4d.hex_8a.Thm_Brocard_berndt_galway_chunk_0783
import Theorems.hex_bf.hex_54.Thm_Brocard_berndt_galway_chunk_0784
import Theorems.hex_e6.hex_0a.Thm_Brocard_berndt_galway_chunk_0785
import Theorems.hex_cc.hex_56.Thm_Brocard_berndt_galway_chunk_0786
import Theorems.hex_cb.hex_40.Thm_Brocard_berndt_galway_chunk_0787
import Theorems.hex_e9.hex_e6.Thm_Brocard_berndt_galway_chunk_0788
import Theorems.hex_35.hex_20.Thm_Brocard_berndt_galway_chunk_0789
import Theorems.hex_15.hex_b7.Thm_Brocard_berndt_galway_chunk_0790

theorem solution (n m : ℕ) (h1 : 133812949 ≤ n) (h2 : n < 142086330) (h : Nat.factorial n + 1 = m ^ 2) : False := by
  rcases Nat.lt_or_ge n 137949640 with hs0 | hs0
  · -- n < 137949640
    rcases Nat.lt_or_ge n 135971223 with hs1 | hs1
    · -- n < 135971223
      rcases Nat.lt_or_ge n 134892086 with hs2 | hs2
      · -- n < 134892086
        rcases Nat.lt_or_ge n 134352517 with hs3 | hs3
        · -- n < 134352517
          rcases Nat.lt_or_ge n 134172661 with hs4 | hs4
          · -- n < 134172661
            rcases Nat.lt_or_ge n 133992805 with hs5 | hs5
            · -- n < 133992805
              exact Brocard.berndt_galway_chunk_0745 n m (by omega) (by omega) h
            · -- n >= 133992805
              exact Brocard.berndt_galway_chunk_0746 n m (by omega) (by omega) h
          · -- n >= 134172661
            exact Brocard.berndt_galway_chunk_0747 n m (by omega) (by omega) h
        · -- n >= 134352517
          rcases Nat.lt_or_ge n 134712230 with hs4 | hs4
          · -- n < 134712230
            rcases Nat.lt_or_ge n 134532374 with hs5 | hs5
            · -- n < 134532374
              exact Brocard.berndt_galway_chunk_0748 n m (by omega) (by omega) h
            · -- n >= 134532374
              exact Brocard.berndt_galway_chunk_0749 n m (by omega) (by omega) h
          · -- n >= 134712230
            exact Brocard.berndt_galway_chunk_0750 n m (by omega) (by omega) h
      · -- n >= 134892086
        rcases Nat.lt_or_ge n 135431654 with hs3 | hs3
        · -- n < 135431654
          rcases Nat.lt_or_ge n 135251798 with hs4 | hs4
          · -- n < 135251798
            rcases Nat.lt_or_ge n 135071942 with hs5 | hs5
            · -- n < 135071942
              exact Brocard.berndt_galway_chunk_0751 n m (by omega) (by omega) h
            · -- n >= 135071942
              exact Brocard.berndt_galway_chunk_0752 n m (by omega) (by omega) h
          · -- n >= 135251798
            exact Brocard.berndt_galway_chunk_0753 n m (by omega) (by omega) h
        · -- n >= 135431654
          rcases Nat.lt_or_ge n 135791366 with hs4 | hs4
          · -- n < 135791366
            rcases Nat.lt_or_ge n 135611510 with hs5 | hs5
            · -- n < 135611510
              exact Brocard.berndt_galway_chunk_0754 n m (by omega) (by omega) h
            · -- n >= 135611510
              exact Brocard.berndt_galway_chunk_0755 n m (by omega) (by omega) h
          · -- n >= 135791366
            exact Brocard.berndt_galway_chunk_0756 n m (by omega) (by omega) h
    · -- n >= 135971223
      rcases Nat.lt_or_ge n 137050359 with hs2 | hs2
      · -- n < 137050359
        rcases Nat.lt_or_ge n 136510791 with hs3 | hs3
        · -- n < 136510791
          rcases Nat.lt_or_ge n 136330935 with hs4 | hs4
          · -- n < 136330935
            rcases Nat.lt_or_ge n 136151079 with hs5 | hs5
            · -- n < 136151079
              exact Brocard.berndt_galway_chunk_0757 n m (by omega) (by omega) h
            · -- n >= 136151079
              exact Brocard.berndt_galway_chunk_0758 n m (by omega) (by omega) h
          · -- n >= 136330935
            exact Brocard.berndt_galway_chunk_0759 n m (by omega) (by omega) h
        · -- n >= 136510791
          rcases Nat.lt_or_ge n 136870503 with hs4 | hs4
          · -- n < 136870503
            rcases Nat.lt_or_ge n 136690647 with hs5 | hs5
            · -- n < 136690647
              exact Brocard.berndt_galway_chunk_0760 n m (by omega) (by omega) h
            · -- n >= 136690647
              exact Brocard.berndt_galway_chunk_0761 n m (by omega) (by omega) h
          · -- n >= 136870503
            exact Brocard.berndt_galway_chunk_0762 n m (by omega) (by omega) h
      · -- n >= 137050359
        rcases Nat.lt_or_ge n 137589928 with hs3 | hs3
        · -- n < 137589928
          rcases Nat.lt_or_ge n 137410071 with hs4 | hs4
          · -- n < 137410071
            rcases Nat.lt_or_ge n 137230215 with hs5 | hs5
            · -- n < 137230215
              exact Brocard.berndt_galway_chunk_0763 n m (by omega) (by omega) h
            · -- n >= 137230215
              exact Brocard.berndt_galway_chunk_0764 n m (by omega) (by omega) h
          · -- n >= 137410071
            exact Brocard.berndt_galway_chunk_0765 n m (by omega) (by omega) h
        · -- n >= 137589928
          rcases Nat.lt_or_ge n 137769784 with hs4 | hs4
          · -- n < 137769784
            exact Brocard.berndt_galway_chunk_0766 n m (by omega) (by omega) h
          · -- n >= 137769784
            exact Brocard.berndt_galway_chunk_0767 n m (by omega) (by omega) h
  · -- n >= 137949640
    rcases Nat.lt_or_ge n 140107913 with hs1 | hs1
    · -- n < 140107913
      rcases Nat.lt_or_ge n 139028776 with hs2 | hs2
      · -- n < 139028776
        rcases Nat.lt_or_ge n 138489208 with hs3 | hs3
        · -- n < 138489208
          rcases Nat.lt_or_ge n 138309352 with hs4 | hs4
          · -- n < 138309352
            rcases Nat.lt_or_ge n 138129496 with hs5 | hs5
            · -- n < 138129496
              exact Brocard.berndt_galway_chunk_0768 n m (by omega) (by omega) h
            · -- n >= 138129496
              exact Brocard.berndt_galway_chunk_0769 n m (by omega) (by omega) h
          · -- n >= 138309352
            exact Brocard.berndt_galway_chunk_0770 n m (by omega) (by omega) h
        · -- n >= 138489208
          rcases Nat.lt_or_ge n 138848920 with hs4 | hs4
          · -- n < 138848920
            rcases Nat.lt_or_ge n 138669064 with hs5 | hs5
            · -- n < 138669064
              exact Brocard.berndt_galway_chunk_0771 n m (by omega) (by omega) h
            · -- n >= 138669064
              exact Brocard.berndt_galway_chunk_0772 n m (by omega) (by omega) h
          · -- n >= 138848920
            exact Brocard.berndt_galway_chunk_0773 n m (by omega) (by omega) h
      · -- n >= 139028776
        rcases Nat.lt_or_ge n 139568345 with hs3 | hs3
        · -- n < 139568345
          rcases Nat.lt_or_ge n 139388489 with hs4 | hs4
          · -- n < 139388489
            rcases Nat.lt_or_ge n 139208633 with hs5 | hs5
            · -- n < 139208633
              exact Brocard.berndt_galway_chunk_0774 n m (by omega) (by omega) h
            · -- n >= 139208633
              exact Brocard.berndt_galway_chunk_0775 n m (by omega) (by omega) h
          · -- n >= 139388489
            exact Brocard.berndt_galway_chunk_0776 n m (by omega) (by omega) h
        · -- n >= 139568345
          rcases Nat.lt_or_ge n 139928057 with hs4 | hs4
          · -- n < 139928057
            rcases Nat.lt_or_ge n 139748201 with hs5 | hs5
            · -- n < 139748201
              exact Brocard.berndt_galway_chunk_0777 n m (by omega) (by omega) h
            · -- n >= 139748201
              exact Brocard.berndt_galway_chunk_0778 n m (by omega) (by omega) h
          · -- n >= 139928057
            exact Brocard.berndt_galway_chunk_0779 n m (by omega) (by omega) h
    · -- n >= 140107913
      rcases Nat.lt_or_ge n 141187050 with hs2 | hs2
      · -- n < 141187050
        rcases Nat.lt_or_ge n 140647482 with hs3 | hs3
        · -- n < 140647482
          rcases Nat.lt_or_ge n 140467625 with hs4 | hs4
          · -- n < 140467625
            rcases Nat.lt_or_ge n 140287769 with hs5 | hs5
            · -- n < 140287769
              exact Brocard.berndt_galway_chunk_0780 n m (by omega) (by omega) h
            · -- n >= 140287769
              exact Brocard.berndt_galway_chunk_0781 n m (by omega) (by omega) h
          · -- n >= 140467625
            exact Brocard.berndt_galway_chunk_0782 n m (by omega) (by omega) h
        · -- n >= 140647482
          rcases Nat.lt_or_ge n 141007194 with hs4 | hs4
          · -- n < 141007194
            rcases Nat.lt_or_ge n 140827338 with hs5 | hs5
            · -- n < 140827338
              exact Brocard.berndt_galway_chunk_0783 n m (by omega) (by omega) h
            · -- n >= 140827338
              exact Brocard.berndt_galway_chunk_0784 n m (by omega) (by omega) h
          · -- n >= 141007194
            exact Brocard.berndt_galway_chunk_0785 n m (by omega) (by omega) h
      · -- n >= 141187050
        rcases Nat.lt_or_ge n 141726618 with hs3 | hs3
        · -- n < 141726618
          rcases Nat.lt_or_ge n 141546762 with hs4 | hs4
          · -- n < 141546762
            rcases Nat.lt_or_ge n 141366906 with hs5 | hs5
            · -- n < 141366906
              exact Brocard.berndt_galway_chunk_0786 n m (by omega) (by omega) h
            · -- n >= 141366906
              exact Brocard.berndt_galway_chunk_0787 n m (by omega) (by omega) h
          · -- n >= 141546762
            exact Brocard.berndt_galway_chunk_0788 n m (by omega) (by omega) h
        · -- n >= 141726618
          rcases Nat.lt_or_ge n 141906474 with hs4 | hs4
          · -- n < 141906474
            exact Brocard.berndt_galway_chunk_0789 n m (by omega) (by omega) h
          · -- n >= 141906474
            exact Brocard.berndt_galway_chunk_0790 n m (by omega) (by omega) h
