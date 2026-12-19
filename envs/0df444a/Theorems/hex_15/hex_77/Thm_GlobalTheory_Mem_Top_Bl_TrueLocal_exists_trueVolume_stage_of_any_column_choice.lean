-- Prove2me | Theorems.hex_15.hex_77.Thm_GlobalTheory_Mem_Top_Bl_TrueLocal_exists_trueVolume_stage_of_any_column_choice
-- name    : GlobalTheory.Mem.Top.Bl.TrueLocal.exists_trueVolume_stage_of_any_column_choice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T07:24:54.280774+00:00
-- url     : https://prove2.me/theorems/15772fd5-3805-53bd-bc15-7590682b0e22
-- title:
--   True Local: exists true Volume stage of any column choice
-- statement:
--   The True Local construction uses the exists true Volume stage of any column choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGIs.lean#L146-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGIs.lean#L146-L160

import Mathlib
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WithTrue
import Definitions.hex_97.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRecGOfIsLocalFamily
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLayerConditionsTrueColumnsLaterStages
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullHermitianColumnsTrueColumnsStatement
import Definitions.hex_92.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdditiveCharacterTypePrimesValuesCoefficientFielStatement
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolumeStatement
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Joints
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGIs
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TrueLocal
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob GlobalTheory.Mem.TruePeriods GlobalTheory.Mem.PeriodTie
open Formalism.MainNotions.G Formalism.L2.G IsDedekindDomain Formalism.UG Formalism.L2.Forms GlobalTheory.Mem.ConcreteRecord GlobalTheory.Mem.Top.ColOwe GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem.Top.GroupRetwisting
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
set_option maxHeartbeats 8000000

theorem GlobalTheory.Mem.Top.Bl.TrueLocal.exists_trueVolume_stage_of_any_column_choice (p : WP) : StepW p fun K B f T w => ∃ G : GJStage B w.C, GIs2 K w G := by sorry
