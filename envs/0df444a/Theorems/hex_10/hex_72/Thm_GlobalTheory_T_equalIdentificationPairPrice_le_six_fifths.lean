-- Prove2me | Theorems.hex_10.hex_72.Thm_GlobalTheory_T_equalIdentificationPairPrice_le_six_fifths
-- name    : GlobalTheory.T.equalIdentificationPairPrice_le_six_fifths
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:31:39.887478+00:00
-- url     : https://prove2.me/theorems/10725824-afbf-50f6-a3b4-f3b1bacc4977
-- title:
--   T: equal Identification Pair Price le six fifths
-- statement:
--   The T construction uses the equal Identification Pair Price le six fifths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqualIdentificationPairPriceLeSixFifthsStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqualIdentificationPairPriceLeSixFifthsStatement.lean#L17-L18

import Mathlib
import Definitions.hex_19.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqualIdentificationPairPriceLeSixFifths
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Definitions.hex_80.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagSmall
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FinrankLeRankOnAdd
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_73.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ExpQuarterMulExpQuarterLeTwo
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CorankOneIsEquivalenceOnRow
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_17.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqualIdentificationPairPriceLeSixFifthsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 GlobalTheory.Core.Diag GlobalTheory.Core.Deg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.equalIdentificationPairPrice_le_six_fifths : ∀ (C' Cl Cg cb Cw cT CT C0 : ℝ) (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X), Formalism.MainNotions.NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cw cT CT C0 → PgC Y ≤ 6 / 5 := by sorry
