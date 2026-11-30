-- Prove2me | Theorems.hex_0d.hex_da.Thm_GlobalTheory_WeilTieCompare_splitMod_pos
-- name    : GlobalTheory.WeilTieCompare.splitMod_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:22:46.932126+00:00
-- url     : https://prove2.me/theorems/0dda1b1c-0b41-59bf-9616-046430ed6e1e
-- title:
--   Weil Tie Compare: split Mod pos
-- statement:
--   The Weil Tie Compare construction uses the split Mod pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaContinuous.lean#L216-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaContinuous.lean#L216-L220

import Mathlib
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsAddHaarMeasureIsAddFundamentalDomainPrei
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_c9.hex_a8.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsJunkLiftNotVanishing
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.WeilTieCompare.splitMod_pos {v} {e : AE D} (he : HeisenbergWeilMatrices.IsSplitIdem D v e) (A B : HSp D) (p : GA D A × GA D B) :
    0 < HeisenbergWeilMatrices.splitMod A B v e p := by sorry
