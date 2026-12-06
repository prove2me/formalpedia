-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_completeChapterNinePenaltyConventionsV4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:24:38.348382+00:00
-- url     : https://prove2.me/submissions/9a86abe1-7543-44a2-ac2c-af0c1f05dba4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_1f.hex_bf.Def_Kyprianou_Ch09_GameRegimesExplicitTerminal
import Definitions.hex_a4.hex_ad.Def_Kyprianou_Ch09_SourceCertificates
import Definitions.hex_29.hex_30.Def_Kyprianou_Ch09_AppellSourceCorrected
import Definitions.hex_2b.hex_98.Def_Kyprianou_Ch09_ClockCorrectedProps
import Definitions.hex_cc.hex_06.Def_Kyprianou_Ch09_GameVerificationCorrected
import Theorems.hex_c2.hex_c3.Thm_Kyprianou_Ch09_stageC_result_9_1
import Theorems.hex_8c.hex_28.Thm_Kyprianou_Ch09_stageC_result_9_2_v2
import Theorems.hex_14.hex_38.Thm_Kyprianou_Ch09_stageC_result_9_3_v2
import Theorems.hex_63.hex_27.Thm_Kyprianou_Ch09_stageC_result_9_4_v2
import Theorems.hex_61.hex_6a.Thm_Kyprianou_Ch09_stageC_result_9_6_v2
import Theorems.hex_2e.hex_31.Thm_Kyprianou_Ch09_stageC_result_9_7
import Theorems.hex_1f.hex_57.Thm_Kyprianou_Ch09_stageC_result_9_8_corrected
import Theorems.hex_d2.hex_5e.Thm_Kyprianou_Ch09_stageC_result_9_9
import Theorems.hex_b5.hex_b3.Thm_Kyprianou_Ch09_stageC_result_9_10
import Theorems.hex_b4.hex_08.Thm_Kyprianou_Ch09_stageC_result_9_11
import Theorems.hex_5c.hex_9f.Thm_Kyprianou_Ch09_stageC_result_9_12
import Theorems.hex_65.hex_5c.Thm_Kyprianou_Ch09_Games_correctedGameSaddleVerificationV2
import Theorems.hex_44.hex_c1.Thm_Kyprianou_Ch09_Games_twoPenaltyRegimesExplicitTerminalV1
import Theorems.hex_12.hex_d7.Thm_Kyprianou_Ch09_stageC_result_9_15
import Theorems.hex_54.hex_a7.Thm_Kyprianou_Ch09_stageC_exercise_9_1_v2
import Theorems.hex_f0.hex_9a.Thm_Kyprianou_Ch09_stageC_exercise_9_2

open Kyprianou.Ch09
universe v
set_option autoImplicit false

theorem solution :
    certificate_result_9_1 ∧
    mckeanValueAndThresholdV2 ∧
    spectrallyNegativeMckeanScaleV2 ∧
    mckeanContinuousSmoothFitV2 ∧
    novikovShiryaevOptimalStoppingV2 ∧
    certificate_result_9_7 ∧
    certificate_result_9_8_corrected.{v} ∧
    certificate_result_9_9 ∧
    certificate_result_9_10 ∧
    certificate_result_9_11 ∧
    certificate_result_9_12 ∧
    gameSaddleVerificationV2 ∧
    gameTwoPenaltyRegimesWithExplicitConventions ∧
    certificate_result_9_15 ∧
    exercise9_1V2 ∧
    certificate_exercise_9_2 := by
  exact ⟨Kyprianou.Ch09.stageC_result_9_1,
    Kyprianou.Ch09.stageC_result_9_2_v2,
    Kyprianou.Ch09.stageC_result_9_3_v2,
    Kyprianou.Ch09.stageC_result_9_4_v2,
    Kyprianou.Ch09.stageC_result_9_6_v2,
    Kyprianou.Ch09.stageC_result_9_7,
    Kyprianou.Ch09.stageC_result_9_8_corrected,
    Kyprianou.Ch09.stageC_result_9_9,
    Kyprianou.Ch09.stageC_result_9_10,
    Kyprianou.Ch09.stageC_result_9_11,
    Kyprianou.Ch09.stageC_result_9_12,
    Kyprianou.Ch09.Games.correctedGameSaddleVerificationV2,
    Kyprianou.Ch09.Games.twoPenaltyRegimesExplicitTerminalV1,
    Kyprianou.Ch09.stageC_result_9_15,
    Kyprianou.Ch09.stageC_exercise_9_1_v2,
    Kyprianou.Ch09.stageC_exercise_9_2⟩
