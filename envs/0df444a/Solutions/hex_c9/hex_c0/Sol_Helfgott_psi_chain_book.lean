-- Prove2me | solution 1 for Helfgott.psi_chain_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T11:40:18.467602+00:00
-- url     : https://prove2.me/submissions/ae258a75-3aae-46b4-9ea0-fc2e4dc68014

import Mathlib
import Theorems.hex_28.hex_43.Thm_Helfgott_grp0_book
import Theorems.hex_94.hex_c4.Thm_Helfgott_grp1_book
import Theorems.hex_da.hex_55.Thm_Helfgott_grp2_book
import Theorems.hex_e6.hex_f7.Thm_Helfgott_grp3_book
import Theorems.hex_a4.hex_55.Thm_Helfgott_grp4_book
import Theorems.hex_23.hex_e1.Thm_Helfgott_grp5_book
import Theorems.hex_cc.hex_e0.Thm_Helfgott_grp6_book
import Theorems.hex_01.hex_55.Thm_Helfgott_grp7_book
import Theorems.hex_b1.hex_98.Thm_Helfgott_grp8_book
import Theorems.hex_3a.hex_a4.Thm_Helfgott_grp9_book
import Theorems.hex_13.hex_9a.Thm_Helfgott_grp10_book
import Theorems.hex_ab.hex_5a.Thm_Helfgott_grp11_book
import Theorems.hex_0a.hex_ef.Thm_Helfgott_grp12_book
import Theorems.hex_55.hex_2b.Thm_Helfgott_grp13_book
import Theorems.hex_a3.hex_7e.Thm_Helfgott_grp14_book
import Theorems.hex_ca.hex_ce.Thm_Helfgott_grp15_book
import Theorems.hex_4d.hex_e5.Thm_Helfgott_grp16_book
import Theorems.hex_ff.hex_c1.Thm_Helfgott_grp17_book
import Theorems.hex_2e.hex_94.Thm_Helfgott_grp18_book
import Theorems.hex_2d.hex_29.Thm_Helfgott_grp19_book
import Theorems.hex_13.hex_6b.Thm_Helfgott_grp20_book
import Theorems.hex_ac.hex_93.Thm_Helfgott_grp21_book
import Theorems.hex_4f.hex_f2.Thm_Helfgott_grp22_book
import Theorems.hex_0a.hex_d4.Thm_Helfgott_grp23_book
import Theorems.hex_da.hex_9e.Thm_Helfgott_grp24_book
import Theorems.hex_2f.hex_59.Thm_Helfgott_grp25_book
import Theorems.hex_0e.hex_bf.Thm_Helfgott_grp26_book
import Theorems.hex_b7.hex_a1.Thm_Helfgott_grp27_book
import Theorems.hex_96.hex_f9.Thm_Helfgott_grp28_book
import Theorems.hex_2b.hex_c1.Thm_Helfgott_grp29_book
import Theorems.hex_ae.hex_11.Thm_Helfgott_grp30_book
import Theorems.hex_19.hex_7a.Thm_Helfgott_grp31_book
import Theorems.hex_75.hex_0e.Thm_Helfgott_grp32_book
import Theorems.hex_3e.hex_3d.Thm_Helfgott_grp33_book
import Theorems.hex_d4.hex_e2.Thm_Helfgott_grp34_book
import Theorems.hex_c3.hex_26.Thm_Helfgott_grp35_book
import Theorems.hex_e8.hex_a9.Thm_Helfgott_grp36_book
import Theorems.hex_cc.hex_7a.Thm_Helfgott_grp37_book
import Theorems.hex_9f.hex_16.Thm_Helfgott_grp38_book
open PsiFinite
set_option maxHeartbeats 800000

theorem solution : Step 10000 ⟨10013396693262983521053440538486993, 10013396693263160145856910841316409, 9210340371976077481578637322766, 9210340371976219110227839171900⟩ 10000000000 ⟨10000041663657657182357308769541526478554, 10000042576031513067834400412816526806254, 23025850929940351585686484898885, 23025850929940493214335794934502⟩ := by
  exact (Helfgott.grp0_book.comp (Helfgott.grp1_book.comp (Helfgott.grp2_book.comp (Helfgott.grp3_book.comp (Helfgott.grp4_book.comp (Helfgott.grp5_book.comp (Helfgott.grp6_book.comp (Helfgott.grp7_book.comp (Helfgott.grp8_book.comp (Helfgott.grp9_book.comp (Helfgott.grp10_book.comp (Helfgott.grp11_book.comp (Helfgott.grp12_book.comp (Helfgott.grp13_book.comp (Helfgott.grp14_book.comp (Helfgott.grp15_book.comp (Helfgott.grp16_book.comp (Helfgott.grp17_book.comp (Helfgott.grp18_book.comp (Helfgott.grp19_book.comp (Helfgott.grp20_book.comp (Helfgott.grp21_book.comp (Helfgott.grp22_book.comp (Helfgott.grp23_book.comp (Helfgott.grp24_book.comp (Helfgott.grp25_book.comp (Helfgott.grp26_book.comp (Helfgott.grp27_book.comp (Helfgott.grp28_book.comp (Helfgott.grp29_book.comp (Helfgott.grp30_book.comp (Helfgott.grp31_book.comp (Helfgott.grp32_book.comp (Helfgott.grp33_book.comp (Helfgott.grp34_book.comp (Helfgott.grp35_book.comp (Helfgott.grp36_book.comp (Helfgott.grp37_book.comp Helfgott.grp38_book))))))))))))))))))))))))))))))))))))))
