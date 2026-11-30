-- Prove2me | solution 1 for GeneralCK.CKFast.Band.minors_pos_u67108864_83886080_r62914560_838860800
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-09-27T11:37:54.904974+00:00
-- url     : https://prove2.me/submissions/e309ef80-3f0d-4fa1-a2ac-72b23242e613

import Theorems.hex_69.hex_24.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_69206016_r62914560_68976640
import Theorems.hex_93.hex_1d.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_69206016_r68976640_75038720
import Theorems.hex_48.hex_c1.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_69206016_r75038720_87162880
import Theorems.hex_cc.hex_e1.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_71303168_r111411200_123535360
import Theorems.hex_6e.hex_3d.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_71303168_r123535360_135659520
import Theorems.hex_61.hex_a0.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_71303168_r135659520_159907840
import Theorems.hex_0f.hex_df.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_71303168_r159907840_184156160
import Theorems.hex_b5.hex_0a.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_71303168_r87162880_99287040
import Theorems.hex_a3.hex_de.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_71303168_r99287040_111411200
import Theorems.hex_4e.hex_3e.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_75497472_r184156160_208404480
import Theorems.hex_7b.hex_5d.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_75497472_r208404480_232652800
import Theorems.hex_a4.hex_a1.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_75497472_r232652800_256901120
import Theorems.hex_1b.hex_1f.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_75497472_r256901120_281149440
import Theorems.hex_3c.hex_b3.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_75497472_r281149440_305397760
import Theorems.hex_f1.hex_2e.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_75497472_r305397760_353894400
import Theorems.hex_c4.hex_29.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_75497472_r353894400_402391040
import Theorems.hex_d0.hex_1c.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_75497472_r402391040_450887680
import Theorems.hex_e4.hex_0b.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_83886080_r450887680_499384320
import Theorems.hex_e6.hex_d4.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_83886080_r499384320_547880960
import Theorems.hex_bf.hex_3e.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_83886080_r547880960_596377600
import Theorems.hex_d1.hex_d5.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_83886080_r596377600_644874240
import Theorems.hex_2c.hex_f1.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_83886080_r644874240_741867520
import Theorems.hex_0b.hex_4c.Thm_GeneralCK_CKFast_Band_minors_pos_u67108864_83886080_r741867520_838860800
import Theorems.hex_8d.hex_70.Thm_GeneralCK_CKFast_Band_minors_pos_u69206016_71303168_r62914560_68976640
import Theorems.hex_d6.hex_a8.Thm_GeneralCK_CKFast_Band_minors_pos_u69206016_71303168_r68976640_75038720
import Theorems.hex_96.hex_75.Thm_GeneralCK_CKFast_Band_minors_pos_u69206016_71303168_r75038720_87162880
import Theorems.hex_93.hex_9e.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_73400320_r62914560_68976640
import Theorems.hex_fa.hex_07.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_73400320_r68976640_75038720
import Theorems.hex_10.hex_8c.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_73400320_r75038720_87162880
import Theorems.hex_fd.hex_0c.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_73400320_r87162880_99287040
import Theorems.hex_aa.hex_b7.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_75497472_r111411200_123535360
import Theorems.hex_40.hex_ea.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_75497472_r123535360_135659520
import Theorems.hex_e0.hex_be.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_75497472_r135659520_159907840
import Theorems.hex_4a.hex_fd.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_75497472_r159907840_184156160
import Theorems.hex_62.hex_5f.Thm_GeneralCK_CKFast_Band_minors_pos_u71303168_75497472_r99287040_111411200
import Theorems.hex_8d.hex_73.Thm_GeneralCK_CKFast_Band_minors_pos_u73400320_75497472_r62914560_68976640
import Theorems.hex_ef.hex_0b.Thm_GeneralCK_CKFast_Band_minors_pos_u73400320_75497472_r68976640_75038720
import Theorems.hex_1c.hex_0c.Thm_GeneralCK_CKFast_Band_minors_pos_u73400320_75497472_r75038720_87162880
import Theorems.hex_79.hex_c2.Thm_GeneralCK_CKFast_Band_minors_pos_u73400320_75497472_r87162880_99287040
import Theorems.hex_77.hex_75.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_77594624_r62914560_68976640
import Theorems.hex_0b.hex_90.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_77594624_r68976640_75038720
import Theorems.hex_f5.hex_42.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_77594624_r75038720_87162880
import Theorems.hex_2c.hex_60.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_77594624_r87162880_99287040
import Theorems.hex_fb.hex_c7.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_79691776_r111411200_123535360
import Theorems.hex_18.hex_f2.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_79691776_r123535360_135659520
import Theorems.hex_5b.hex_de.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_79691776_r135659520_159907840
import Theorems.hex_cc.hex_ed.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_79691776_r159907840_184156160
import Theorems.hex_2b.hex_a6.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_79691776_r184156160_208404480
import Theorems.hex_09.hex_fb.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_79691776_r99287040_111411200
import Theorems.hex_5c.hex_85.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_83886080_r208404480_232652800
import Theorems.hex_1d.hex_3d.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_83886080_r232652800_256901120
import Theorems.hex_d9.hex_03.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_83886080_r256901120_281149440
import Theorems.hex_c0.hex_b9.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_83886080_r281149440_305397760
import Theorems.hex_d1.hex_43.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_83886080_r305397760_353894400
import Theorems.hex_ea.hex_e9.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_83886080_r353894400_402391040
import Theorems.hex_ee.hex_d4.Thm_GeneralCK_CKFast_Band_minors_pos_u75497472_83886080_r402391040_450887680
import Theorems.hex_09.hex_38.Thm_GeneralCK_CKFast_Band_minors_pos_u77594624_79691776_r62914560_68976640
import Theorems.hex_59.hex_90.Thm_GeneralCK_CKFast_Band_minors_pos_u77594624_79691776_r68976640_75038720
import Theorems.hex_b5.hex_54.Thm_GeneralCK_CKFast_Band_minors_pos_u77594624_79691776_r75038720_87162880
import Theorems.hex_29.hex_36.Thm_GeneralCK_CKFast_Band_minors_pos_u77594624_79691776_r87162880_99287040
import Theorems.hex_f3.hex_a5.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_81788928_r62914560_68976640
import Theorems.hex_87.hex_4a.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_81788928_r68976640_75038720
import Theorems.hex_f2.hex_91.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_81788928_r75038720_87162880
import Theorems.hex_19.hex_6c.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_81788928_r87162880_99287040
import Theorems.hex_19.hex_73.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_83886080_r111411200_123535360
import Theorems.hex_96.hex_e6.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_83886080_r123535360_135659520
import Theorems.hex_90.hex_53.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_83886080_r135659520_147783680
import Theorems.hex_24.hex_2d.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_83886080_r147783680_159907840
import Theorems.hex_55.hex_b2.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_83886080_r159907840_184156160
import Theorems.hex_9e.hex_47.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_83886080_r184156160_208404480
import Theorems.hex_84.hex_04.Thm_GeneralCK_CKFast_Band_minors_pos_u79691776_83886080_r99287040_111411200
import Theorems.hex_b1.hex_7a.Thm_GeneralCK_CKFast_Band_minors_pos_u81788928_83886080_r62914560_68976640
import Theorems.hex_58.hex_9b.Thm_GeneralCK_CKFast_Band_minors_pos_u81788928_83886080_r68976640_75038720
import Theorems.hex_9c.hex_7a.Thm_GeneralCK_CKFast_Band_minors_pos_u81788928_83886080_r75038720_87162880
import Theorems.hex_27.hex_2e.Thm_GeneralCK_CKFast_Band_minors_pos_u81788928_83886080_r87162880_99287040

theorem solution : ∀ u rho : ℝ, u ∈ Set.Icc (2/25 : ℝ) (1/10 : ℝ) →
    rho ∈ Set.Icc (3/40 : ℝ) (1 : ℝ) → rho < 1 →
      0 < GeneralCK.Correction.Mleft (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) ∧
      0 < GeneralCK.Correction.Mdet (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) := by
  intro u rho hu hr hr1
  rcases le_or_gt rho (43/80 : ℝ) with h | h
  · have hr : rho ∈ Set.Icc (3/40 : ℝ) (43/80 : ℝ) := ⟨hr.1, h⟩
    rcases le_or_gt rho (49/160 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (49/160 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (61/320 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (3/40 : ℝ) (61/320 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (17/128 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (3/40 : ℝ) (17/128 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (2/25 : ℝ) (9/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (133/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (3/40 : ℝ) (133/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (17/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (2/25 : ℝ) (17/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (229/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (3/40 : ℝ) (229/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (33/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (2/25 : ℝ) (33/400 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u67108864_69206016_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u67108864_69206016_r68976640_75038720 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (33/400 : ℝ) (17/200 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u69206016_71303168_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u69206016_71303168_r68976640_75038720 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (229/2560 : ℝ) (133/1280 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (33/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (2/25 : ℝ) (33/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u67108864_69206016_r75038720_87162880 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (33/400 : ℝ) (17/200 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u69206016_71303168_r75038720_87162880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/200 : ℝ) (9/100 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (229/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (3/40 : ℝ) (229/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (7/80 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (17/200 : ℝ) (7/80 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u71303168_73400320_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u71303168_73400320_r68976640_75038720 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (7/80 : ℝ) (9/100 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u73400320_75497472_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u73400320_75497472_r68976640_75038720 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (229/2560 : ℝ) (133/1280 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (7/80 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (17/200 : ℝ) (7/80 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u71303168_73400320_r75038720_87162880 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (7/80 : ℝ) (9/100 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u73400320_75497472_r75038720_87162880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (17/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (2/25 : ℝ) (17/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (303/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (303/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u67108864_71303168_r87162880_99287040 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (303/2560 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u67108864_71303168_r99287040_111411200 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/200 : ℝ) (9/100 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (303/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (303/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (7/80 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (17/200 : ℝ) (7/80 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u71303168_73400320_r87162880_99287040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (7/80 : ℝ) (9/100 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u73400320_75497472_r87162880_99287040 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (303/2560 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u71303168_75497472_r99287040_111411200 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/100 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (133/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (3/40 : ℝ) (133/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (19/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/100 : ℝ) (19/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (229/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (3/40 : ℝ) (229/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (37/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (9/100 : ℝ) (37/400 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u75497472_77594624_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u75497472_77594624_r68976640_75038720 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (37/400 : ℝ) (19/200 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u77594624_79691776_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u77594624_79691776_r68976640_75038720 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (229/2560 : ℝ) (133/1280 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (37/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (9/100 : ℝ) (37/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u75497472_77594624_r75038720_87162880 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (37/400 : ℝ) (19/200 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u77594624_79691776_r75038720_87162880 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/200 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (229/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (3/40 : ℝ) (229/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (39/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (19/200 : ℝ) (39/400 : ℝ) := ⟨hu.1, h⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u79691776_81788928_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u79691776_81788928_r68976640_75038720 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (39/400 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                    rcases le_or_gt rho (421/5120 : ℝ) with h | h
                    · have hr : rho ∈ Set.Icc (3/40 : ℝ) (421/5120 : ℝ) := ⟨hr.1, h⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u81788928_83886080_r62914560_68976640 u rho hu hr hr1
                    · have hr : rho ∈ Set.Icc (421/5120 : ℝ) (229/2560 : ℝ) := ⟨h.le, hr.2⟩
                      exact GeneralCK.CKFast.Band.minors_pos_u81788928_83886080_r68976640_75038720 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (229/2560 : ℝ) (133/1280 : ℝ) := ⟨h.le, hr.2⟩
                  rcases le_or_gt u (39/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (19/200 : ℝ) (39/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u79691776_81788928_r75038720_87162880 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (39/400 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u81788928_83886080_r75038720_87162880 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (19/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/100 : ℝ) (19/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (303/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (303/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (37/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (9/100 : ℝ) (37/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u75497472_77594624_r87162880_99287040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (37/400 : ℝ) (19/200 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u77594624_79691776_r87162880_99287040 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (303/2560 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u75497472_79691776_r99287040_111411200 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/200 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (303/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (133/1280 : ℝ) (303/2560 : ℝ) := ⟨hr.1, h⟩
                  rcases le_or_gt u (39/400 : ℝ) with h | h
                  · have hu : u ∈ Set.Icc (19/200 : ℝ) (39/400 : ℝ) := ⟨hu.1, h⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u79691776_81788928_r87162880_99287040 u rho hu hr hr1
                  · have hu : u ∈ Set.Icc (39/400 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                    exact GeneralCK.CKFast.Band.minors_pos_u81788928_83886080_r87162880_99287040 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (303/2560 : ℝ) (17/128 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u79691776_83886080_r99287040_111411200 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (17/128 : ℝ) (61/320 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (2/25 : ℝ) (9/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (207/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/128 : ℝ) (207/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (17/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (2/25 : ℝ) (17/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (377/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/128 : ℝ) (377/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u67108864_71303168_r111411200_123535360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (377/2560 : ℝ) (207/1280 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u67108864_71303168_r123535360_135659520 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/200 : ℝ) (9/100 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (377/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/128 : ℝ) (377/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u71303168_75497472_r111411200_123535360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (377/2560 : ℝ) (207/1280 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u71303168_75497472_r123535360_135659520 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (207/1280 : ℝ) (61/320 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (17/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (2/25 : ℝ) (17/200 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u67108864_71303168_r135659520_159907840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/200 : ℝ) (9/100 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u71303168_75497472_r135659520_159907840 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/100 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (207/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (17/128 : ℝ) (207/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (19/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/100 : ℝ) (19/200 : ℝ) := ⟨hu.1, h⟩
                rcases le_or_gt rho (377/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/128 : ℝ) (377/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u75497472_79691776_r111411200_123535360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (377/2560 : ℝ) (207/1280 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u75497472_79691776_r123535360_135659520 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/200 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (377/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (17/128 : ℝ) (377/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u79691776_83886080_r111411200_123535360 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (377/2560 : ℝ) (207/1280 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u79691776_83886080_r123535360_135659520 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (207/1280 : ℝ) (61/320 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (19/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/100 : ℝ) (19/200 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u75497472_79691776_r135659520_159907840 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/200 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                rcases le_or_gt rho (451/2560 : ℝ) with h | h
                · have hr : rho ∈ Set.Icc (207/1280 : ℝ) (451/2560 : ℝ) := ⟨hr.1, h⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u79691776_83886080_r135659520_147783680 u rho hu hr hr1
                · have hr : rho ∈ Set.Icc (451/2560 : ℝ) (61/320 : ℝ) := ⟨h.le, hr.2⟩
                  exact GeneralCK.CKFast.Band.minors_pos_u79691776_83886080_r147783680_159907840 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (61/320 : ℝ) (49/160 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (159/640 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (61/320 : ℝ) (159/640 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (2/25 : ℝ) (9/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (281/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/320 : ℝ) (281/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (17/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (2/25 : ℝ) (17/200 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u67108864_71303168_r159907840_184156160 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (17/200 : ℝ) (9/100 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u71303168_75497472_r159907840_184156160 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (281/1280 : ℝ) (159/640 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u67108864_75497472_r184156160_208404480 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/100 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (281/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (61/320 : ℝ) (281/1280 : ℝ) := ⟨hr.1, h⟩
              rcases le_or_gt u (19/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/100 : ℝ) (19/200 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u75497472_79691776_r159907840_184156160 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/200 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u79691776_83886080_r159907840_184156160 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (281/1280 : ℝ) (159/640 : ℝ) := ⟨h.le, hr.2⟩
              rcases le_or_gt u (19/200 : ℝ) with h | h
              · have hu : u ∈ Set.Icc (9/100 : ℝ) (19/200 : ℝ) := ⟨hu.1, h⟩
                exact GeneralCK.CKFast.Band.minors_pos_u75497472_79691776_r184156160_208404480 u rho hu hr hr1
              · have hu : u ∈ Set.Icc (19/200 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
                exact GeneralCK.CKFast.Band.minors_pos_u79691776_83886080_r184156160_208404480 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (159/640 : ℝ) (49/160 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (2/25 : ℝ) (9/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (71/256 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (159/640 : ℝ) (71/256 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u67108864_75497472_r208404480_232652800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (71/256 : ℝ) (49/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u67108864_75497472_r232652800_256901120 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/100 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (71/256 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (159/640 : ℝ) (71/256 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u75497472_83886080_r208404480_232652800 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (71/256 : ℝ) (49/160 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u75497472_83886080_r232652800_256901120 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (49/160 : ℝ) (43/80 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (27/64 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (49/160 : ℝ) (27/64 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (233/640 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (49/160 : ℝ) (233/640 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (2/25 : ℝ) (9/100 : ℝ) := ⟨hu.1, h⟩
            rcases le_or_gt rho (429/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (49/160 : ℝ) (429/1280 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u67108864_75497472_r256901120_281149440 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (429/1280 : ℝ) (233/640 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u67108864_75497472_r281149440_305397760 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/100 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
            rcases le_or_gt rho (429/1280 : ℝ) with h | h
            · have hr : rho ∈ Set.Icc (49/160 : ℝ) (429/1280 : ℝ) := ⟨hr.1, h⟩
              exact GeneralCK.CKFast.Band.minors_pos_u75497472_83886080_r256901120_281149440 u rho hu hr hr1
            · have hr : rho ∈ Set.Icc (429/1280 : ℝ) (233/640 : ℝ) := ⟨h.le, hr.2⟩
              exact GeneralCK.CKFast.Band.minors_pos_u75497472_83886080_r281149440_305397760 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (233/640 : ℝ) (27/64 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (2/25 : ℝ) (9/100 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u67108864_75497472_r305397760_353894400 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/100 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u75497472_83886080_r305397760_353894400 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (27/64 : ℝ) (43/80 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (307/640 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (27/64 : ℝ) (307/640 : ℝ) := ⟨hr.1, h⟩
          rcases le_or_gt u (9/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (2/25 : ℝ) (9/100 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u67108864_75497472_r353894400_402391040 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/100 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u75497472_83886080_r353894400_402391040 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (307/640 : ℝ) (43/80 : ℝ) := ⟨h.le, hr.2⟩
          rcases le_or_gt u (9/100 : ℝ) with h | h
          · have hu : u ∈ Set.Icc (2/25 : ℝ) (9/100 : ℝ) := ⟨hu.1, h⟩
            exact GeneralCK.CKFast.Band.minors_pos_u67108864_75497472_r402391040_450887680 u rho hu hr hr1
          · have hu : u ∈ Set.Icc (9/100 : ℝ) (1/10 : ℝ) := ⟨h.le, hu.2⟩
            exact GeneralCK.CKFast.Band.minors_pos_u75497472_83886080_r402391040_450887680 u rho hu hr hr1
  · have hr : rho ∈ Set.Icc (43/80 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
    rcases le_or_gt rho (123/160 : ℝ) with h | h
    · have hr : rho ∈ Set.Icc (43/80 : ℝ) (123/160 : ℝ) := ⟨hr.1, h⟩
      rcases le_or_gt rho (209/320 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (43/80 : ℝ) (209/320 : ℝ) := ⟨hr.1, h⟩
        rcases le_or_gt rho (381/640 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (43/80 : ℝ) (381/640 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u67108864_83886080_r450887680_499384320 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (381/640 : ℝ) (209/320 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u67108864_83886080_r499384320_547880960 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (209/320 : ℝ) (123/160 : ℝ) := ⟨h.le, hr.2⟩
        rcases le_or_gt rho (91/128 : ℝ) with h | h
        · have hr : rho ∈ Set.Icc (209/320 : ℝ) (91/128 : ℝ) := ⟨hr.1, h⟩
          exact GeneralCK.CKFast.Band.minors_pos_u67108864_83886080_r547880960_596377600 u rho hu hr hr1
        · have hr : rho ∈ Set.Icc (91/128 : ℝ) (123/160 : ℝ) := ⟨h.le, hr.2⟩
          exact GeneralCK.CKFast.Band.minors_pos_u67108864_83886080_r596377600_644874240 u rho hu hr hr1
    · have hr : rho ∈ Set.Icc (123/160 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
      rcases le_or_gt rho (283/320 : ℝ) with h | h
      · have hr : rho ∈ Set.Icc (123/160 : ℝ) (283/320 : ℝ) := ⟨hr.1, h⟩
        exact GeneralCK.CKFast.Band.minors_pos_u67108864_83886080_r644874240_741867520 u rho hu hr hr1
      · have hr : rho ∈ Set.Icc (283/320 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
        exact GeneralCK.CKFast.Band.minors_pos_u67108864_83886080_r741867520_838860800 u rho hu hr hr1
