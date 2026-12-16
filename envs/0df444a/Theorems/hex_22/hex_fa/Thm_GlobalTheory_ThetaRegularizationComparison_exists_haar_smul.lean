-- Prove2me | Theorems.hex_22.hex_fa.Thm_GlobalTheory_ThetaRegularizationComparison_exists_haar_smul
-- name    : GlobalTheory.ThetaRegularizationComparison.exists_haar_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:51:35.022199+00:00
-- url     : https://prove2.me/theorems/22fa2fd4-3dbf-5787-adac-468e5c481559
-- title:
--   Theta Regularization Comparison: exists haar smul
-- statement:
--   The Theta Regularization Comparison construction uses the exists haar smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarSmul.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarSmul.lean#L59-L63

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedThetaIntegralValue
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularisingTranslateCombination
import Definitions.hex_a2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLatticeForMatchedFrames
import Definitions.hex_a0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteSupportMulLatticeStabilizerStatement
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigThetaKernelIntegrable
import Definitions.hex_9b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarSmul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.ThetaRegularizationComparison
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.ThetaRegularizationComparison.exists_haar_smul (V : HSp D) (ν ν' : Measure (GA D V)) (h : ν.IsHaarMeasure) (h' : ν'.IsHaarMeasure) :
    ∃ s : NNReal, s ≠ 0 ∧ ν' = s • ν := by sorry
