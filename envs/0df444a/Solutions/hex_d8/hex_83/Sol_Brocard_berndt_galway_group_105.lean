-- Prove2me | solution 1 for Brocard.berndt_galway_group_105
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-14T14:11:58.369322+00:00
-- url     : https://prove2.me/submissions/6bdb205a-27bc-4994-af42-17dfa4a16df2

import Mathlib.Data.Nat.Factorial.Basic
import Theorems.hex_2d.hex_0c.Thm_Brocard_berndt_galway_chunk_4821
import Theorems.hex_10.hex_60.Thm_Brocard_berndt_galway_chunk_4822
import Theorems.hex_3c.hex_69.Thm_Brocard_berndt_galway_chunk_4823
import Theorems.hex_54.hex_18.Thm_Brocard_berndt_galway_chunk_4824
import Theorems.hex_36.hex_31.Thm_Brocard_berndt_galway_chunk_4825
import Theorems.hex_3f.hex_ea.Thm_Brocard_berndt_galway_chunk_4826
import Theorems.hex_98.hex_03.Thm_Brocard_berndt_galway_chunk_4827
import Theorems.hex_c2.hex_28.Thm_Brocard_berndt_galway_chunk_4828
import Theorems.hex_2f.hex_b7.Thm_Brocard_berndt_galway_chunk_4829
import Theorems.hex_58.hex_9f.Thm_Brocard_berndt_galway_chunk_4830
import Theorems.hex_33.hex_fb.Thm_Brocard_berndt_galway_chunk_4831
import Theorems.hex_a2.hex_9b.Thm_Brocard_berndt_galway_chunk_4832
import Theorems.hex_2d.hex_46.Thm_Brocard_berndt_galway_chunk_4833
import Theorems.hex_ed.hex_d1.Thm_Brocard_berndt_galway_chunk_4834
import Theorems.hex_ac.hex_e1.Thm_Brocard_berndt_galway_chunk_4835
import Theorems.hex_bd.hex_c4.Thm_Brocard_berndt_galway_chunk_4836
import Theorems.hex_79.hex_c5.Thm_Brocard_berndt_galway_chunk_4837
import Theorems.hex_09.hex_34.Thm_Brocard_berndt_galway_chunk_4838
import Theorems.hex_3a.hex_54.Thm_Brocard_berndt_galway_chunk_4839
import Theorems.hex_a7.hex_36.Thm_Brocard_berndt_galway_chunk_4840
import Theorems.hex_1b.hex_a6.Thm_Brocard_berndt_galway_chunk_4841
import Theorems.hex_75.hex_f7.Thm_Brocard_berndt_galway_chunk_4842
import Theorems.hex_f8.hex_e8.Thm_Brocard_berndt_galway_chunk_4843
import Theorems.hex_fd.hex_02.Thm_Brocard_berndt_galway_chunk_4844
import Theorems.hex_a5.hex_8b.Thm_Brocard_berndt_galway_chunk_4845
import Theorems.hex_db.hex_74.Thm_Brocard_berndt_galway_chunk_4846
import Theorems.hex_93.hex_ee.Thm_Brocard_berndt_galway_chunk_4847
import Theorems.hex_1e.hex_73.Thm_Brocard_berndt_galway_chunk_4848
import Theorems.hex_04.hex_ba.Thm_Brocard_berndt_galway_chunk_4849
import Theorems.hex_00.hex_2b.Thm_Brocard_berndt_galway_chunk_4850
import Theorems.hex_26.hex_cc.Thm_Brocard_berndt_galway_chunk_4851
import Theorems.hex_19.hex_01.Thm_Brocard_berndt_galway_chunk_4852
import Theorems.hex_fb.hex_10.Thm_Brocard_berndt_galway_chunk_4853
import Theorems.hex_e4.hex_9b.Thm_Brocard_berndt_galway_chunk_4854
import Theorems.hex_30.hex_1a.Thm_Brocard_berndt_galway_chunk_4855
import Theorems.hex_05.hex_8d.Thm_Brocard_berndt_galway_chunk_4856
import Theorems.hex_18.hex_77.Thm_Brocard_berndt_galway_chunk_4857
import Theorems.hex_bf.hex_4f.Thm_Brocard_berndt_galway_chunk_4858
import Theorems.hex_e9.hex_4e.Thm_Brocard_berndt_galway_chunk_4859
import Theorems.hex_7c.hex_7c.Thm_Brocard_berndt_galway_chunk_4860
import Theorems.hex_44.hex_a3.Thm_Brocard_berndt_galway_chunk_4861
import Theorems.hex_c0.hex_a5.Thm_Brocard_berndt_galway_chunk_4862
import Theorems.hex_1e.hex_46.Thm_Brocard_berndt_galway_chunk_4863
import Theorems.hex_7e.hex_93.Thm_Brocard_berndt_galway_chunk_4864
import Theorems.hex_c3.hex_73.Thm_Brocard_berndt_galway_chunk_4865
import Theorems.hex_d6.hex_fb.Thm_Brocard_berndt_galway_chunk_4866

theorem solution (n m : ℕ) (h1 : 866906474 ≤ n) (h2 : n < 875179856) (h : Nat.factorial n + 1 = m ^ 2) : False := by
  rcases Nat.lt_or_ge n 871043165 with hs0 | hs0
  · -- n < 871043165
    rcases Nat.lt_or_ge n 869064748 with hs1 | hs1
    · -- n < 869064748
      rcases Nat.lt_or_ge n 867985611 with hs2 | hs2
      · -- n < 867985611
        rcases Nat.lt_or_ge n 867446043 with hs3 | hs3
        · -- n < 867446043
          rcases Nat.lt_or_ge n 867266187 with hs4 | hs4
          · -- n < 867266187
            rcases Nat.lt_or_ge n 867086330 with hs5 | hs5
            · -- n < 867086330
              exact Brocard.berndt_galway_chunk_4821 n m (by omega) (by omega) h
            · -- n >= 867086330
              exact Brocard.berndt_galway_chunk_4822 n m (by omega) (by omega) h
          · -- n >= 867266187
            exact Brocard.berndt_galway_chunk_4823 n m (by omega) (by omega) h
        · -- n >= 867446043
          rcases Nat.lt_or_ge n 867805755 with hs4 | hs4
          · -- n < 867805755
            rcases Nat.lt_or_ge n 867625899 with hs5 | hs5
            · -- n < 867625899
              exact Brocard.berndt_galway_chunk_4824 n m (by omega) (by omega) h
            · -- n >= 867625899
              exact Brocard.berndt_galway_chunk_4825 n m (by omega) (by omega) h
          · -- n >= 867805755
            exact Brocard.berndt_galway_chunk_4826 n m (by omega) (by omega) h
      · -- n >= 867985611
        rcases Nat.lt_or_ge n 868525179 with hs3 | hs3
        · -- n < 868525179
          rcases Nat.lt_or_ge n 868345323 with hs4 | hs4
          · -- n < 868345323
            rcases Nat.lt_or_ge n 868165467 with hs5 | hs5
            · -- n < 868165467
              exact Brocard.berndt_galway_chunk_4827 n m (by omega) (by omega) h
            · -- n >= 868165467
              exact Brocard.berndt_galway_chunk_4828 n m (by omega) (by omega) h
          · -- n >= 868345323
            exact Brocard.berndt_galway_chunk_4829 n m (by omega) (by omega) h
        · -- n >= 868525179
          rcases Nat.lt_or_ge n 868884892 with hs4 | hs4
          · -- n < 868884892
            rcases Nat.lt_or_ge n 868705035 with hs5 | hs5
            · -- n < 868705035
              exact Brocard.berndt_galway_chunk_4830 n m (by omega) (by omega) h
            · -- n >= 868705035
              exact Brocard.berndt_galway_chunk_4831 n m (by omega) (by omega) h
          · -- n >= 868884892
            exact Brocard.berndt_galway_chunk_4832 n m (by omega) (by omega) h
    · -- n >= 869064748
      rcases Nat.lt_or_ge n 870143884 with hs2 | hs2
      · -- n < 870143884
        rcases Nat.lt_or_ge n 869604316 with hs3 | hs3
        · -- n < 869604316
          rcases Nat.lt_or_ge n 869424460 with hs4 | hs4
          · -- n < 869424460
            rcases Nat.lt_or_ge n 869244604 with hs5 | hs5
            · -- n < 869244604
              exact Brocard.berndt_galway_chunk_4833 n m (by omega) (by omega) h
            · -- n >= 869244604
              exact Brocard.berndt_galway_chunk_4834 n m (by omega) (by omega) h
          · -- n >= 869424460
            exact Brocard.berndt_galway_chunk_4835 n m (by omega) (by omega) h
        · -- n >= 869604316
          rcases Nat.lt_or_ge n 869964028 with hs4 | hs4
          · -- n < 869964028
            rcases Nat.lt_or_ge n 869784172 with hs5 | hs5
            · -- n < 869784172
              exact Brocard.berndt_galway_chunk_4836 n m (by omega) (by omega) h
            · -- n >= 869784172
              exact Brocard.berndt_galway_chunk_4837 n m (by omega) (by omega) h
          · -- n >= 869964028
            exact Brocard.berndt_galway_chunk_4838 n m (by omega) (by omega) h
      · -- n >= 870143884
        rcases Nat.lt_or_ge n 870683453 with hs3 | hs3
        · -- n < 870683453
          rcases Nat.lt_or_ge n 870503597 with hs4 | hs4
          · -- n < 870503597
            rcases Nat.lt_or_ge n 870323741 with hs5 | hs5
            · -- n < 870323741
              exact Brocard.berndt_galway_chunk_4839 n m (by omega) (by omega) h
            · -- n >= 870323741
              exact Brocard.berndt_galway_chunk_4840 n m (by omega) (by omega) h
          · -- n >= 870503597
            exact Brocard.berndt_galway_chunk_4841 n m (by omega) (by omega) h
        · -- n >= 870683453
          rcases Nat.lt_or_ge n 870863309 with hs4 | hs4
          · -- n < 870863309
            exact Brocard.berndt_galway_chunk_4842 n m (by omega) (by omega) h
          · -- n >= 870863309
            exact Brocard.berndt_galway_chunk_4843 n m (by omega) (by omega) h
  · -- n >= 871043165
    rcases Nat.lt_or_ge n 873201438 with hs1 | hs1
    · -- n < 873201438
      rcases Nat.lt_or_ge n 872122302 with hs2 | hs2
      · -- n < 872122302
        rcases Nat.lt_or_ge n 871582733 with hs3 | hs3
        · -- n < 871582733
          rcases Nat.lt_or_ge n 871402877 with hs4 | hs4
          · -- n < 871402877
            rcases Nat.lt_or_ge n 871223021 with hs5 | hs5
            · -- n < 871223021
              exact Brocard.berndt_galway_chunk_4844 n m (by omega) (by omega) h
            · -- n >= 871223021
              exact Brocard.berndt_galway_chunk_4845 n m (by omega) (by omega) h
          · -- n >= 871402877
            exact Brocard.berndt_galway_chunk_4846 n m (by omega) (by omega) h
        · -- n >= 871582733
          rcases Nat.lt_or_ge n 871942446 with hs4 | hs4
          · -- n < 871942446
            rcases Nat.lt_or_ge n 871762589 with hs5 | hs5
            · -- n < 871762589
              exact Brocard.berndt_galway_chunk_4847 n m (by omega) (by omega) h
            · -- n >= 871762589
              exact Brocard.berndt_galway_chunk_4848 n m (by omega) (by omega) h
          · -- n >= 871942446
            exact Brocard.berndt_galway_chunk_4849 n m (by omega) (by omega) h
      · -- n >= 872122302
        rcases Nat.lt_or_ge n 872661870 with hs3 | hs3
        · -- n < 872661870
          rcases Nat.lt_or_ge n 872482014 with hs4 | hs4
          · -- n < 872482014
            rcases Nat.lt_or_ge n 872302158 with hs5 | hs5
            · -- n < 872302158
              exact Brocard.berndt_galway_chunk_4850 n m (by omega) (by omega) h
            · -- n >= 872302158
              exact Brocard.berndt_galway_chunk_4851 n m (by omega) (by omega) h
          · -- n >= 872482014
            exact Brocard.berndt_galway_chunk_4852 n m (by omega) (by omega) h
        · -- n >= 872661870
          rcases Nat.lt_or_ge n 873021582 with hs4 | hs4
          · -- n < 873021582
            rcases Nat.lt_or_ge n 872841726 with hs5 | hs5
            · -- n < 872841726
              exact Brocard.berndt_galway_chunk_4853 n m (by omega) (by omega) h
            · -- n >= 872841726
              exact Brocard.berndt_galway_chunk_4854 n m (by omega) (by omega) h
          · -- n >= 873021582
            exact Brocard.berndt_galway_chunk_4855 n m (by omega) (by omega) h
    · -- n >= 873201438
      rcases Nat.lt_or_ge n 874280575 with hs2 | hs2
      · -- n < 874280575
        rcases Nat.lt_or_ge n 873741007 with hs3 | hs3
        · -- n < 873741007
          rcases Nat.lt_or_ge n 873561151 with hs4 | hs4
          · -- n < 873561151
            rcases Nat.lt_or_ge n 873381294 with hs5 | hs5
            · -- n < 873381294
              exact Brocard.berndt_galway_chunk_4856 n m (by omega) (by omega) h
            · -- n >= 873381294
              exact Brocard.berndt_galway_chunk_4857 n m (by omega) (by omega) h
          · -- n >= 873561151
            exact Brocard.berndt_galway_chunk_4858 n m (by omega) (by omega) h
        · -- n >= 873741007
          rcases Nat.lt_or_ge n 874100719 with hs4 | hs4
          · -- n < 874100719
            rcases Nat.lt_or_ge n 873920863 with hs5 | hs5
            · -- n < 873920863
              exact Brocard.berndt_galway_chunk_4859 n m (by omega) (by omega) h
            · -- n >= 873920863
              exact Brocard.berndt_galway_chunk_4860 n m (by omega) (by omega) h
          · -- n >= 874100719
            exact Brocard.berndt_galway_chunk_4861 n m (by omega) (by omega) h
      · -- n >= 874280575
        rcases Nat.lt_or_ge n 874820143 with hs3 | hs3
        · -- n < 874820143
          rcases Nat.lt_or_ge n 874640287 with hs4 | hs4
          · -- n < 874640287
            rcases Nat.lt_or_ge n 874460431 with hs5 | hs5
            · -- n < 874460431
              exact Brocard.berndt_galway_chunk_4862 n m (by omega) (by omega) h
            · -- n >= 874460431
              exact Brocard.berndt_galway_chunk_4863 n m (by omega) (by omega) h
          · -- n >= 874640287
            exact Brocard.berndt_galway_chunk_4864 n m (by omega) (by omega) h
        · -- n >= 874820143
          rcases Nat.lt_or_ge n 875000000 with hs4 | hs4
          · -- n < 875000000
            exact Brocard.berndt_galway_chunk_4865 n m (by omega) (by omega) h
          · -- n >= 875000000
            exact Brocard.berndt_galway_chunk_4866 n m (by omega) (by omega) h
