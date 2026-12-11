-- Prove2me | Theorems.hex_0b.hex_e1.Thm_GlobalTheory_MassFullLevel_levW_le
-- name    : GlobalTheory.MassFullLevel.levW_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T15:23:00.892278+00:00
-- url     : https://prove2.me/theorems/0be194ae-91ac-549e-bd3e-19bdb11bcd15
-- title:
--   Mass Full Level: lev W le
-- statement:
--   The Mass Full Level construction uses the lev W le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFullLevelMeasure.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFullLevelMeasure.lean#L16-L18

import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_df.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealQuotientVolumeGrowthOfScalarHypotheses
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasLevW
import Definitions.hex_04.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIndexBoundOfPublished
import Definitions.hex_72.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFullLevelMeasure
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6d.hex_d6.Thm_GlobalTheory_HeckeParts_SphAt_full
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open MeasureTheory Formalism.L2.Theta
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MassFullLevel

theorem GlobalTheory.MassFullLevel.levW_le {D : D7} {Tu : Type} (Cl : LevCh D Tu) (i : Fin D.R.m) (P : LevelP Cl.Pg D.R.r ℂ) :
    GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.levW Cl i P ≤ GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.levW Cl i (LevelP.full Cl.Pg D.R.r ℂ) := by sorry
