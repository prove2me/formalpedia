-- Prove2me | Theorems.hex_31.hex_cf.Thm_P2M_GlobalTheory_RawLift_GoodFactor_mt_mul__4dc39f83f555
-- name    : P2M_GlobalTheory_RawLift_GoodFactor_mt_mul__4dc39f83f555
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:59:41.520563+00:00
-- url     : https://prove2.me/theorems/31cf81f1-b7a6-50e5-b20b-e7b846f4f7ce
-- title:
--   P2 M Global Theory Raw Lift Good Factor mt mul  4dc39f83f555: P2 M Global Theory Raw Lift Good Factor mt mul  4dc39f83f555
-- statement:
--   The P2 M Global Theory Raw Lift Good Factor mt mul  4dc39f83f555 construction uses the P2 M Global Theory Raw Lift Good Factor mt mul  4dc39f83f555 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixCoeffFinitePlaceOffLevelConstMul.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixCoeffFinitePlaceOffLevelConstMul.lean#L22-L24

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixCoefficientVacuaUnramifiedPlace
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplit
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalPreimageOfSupportedAtPlaceStatement
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairFixedVectorLatticeVacuumOffLevelsStatement
import Definitions.hex_3b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDatumCharactersUnramifiedOffLevelsStatement
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixCoeffFinitePlaceOffLevelConstMul
import Theorems.hex_94.hex_bc.Thm_P2M_GlobalTheory_Ker_OmRat_mt_mul__f5a9527d5b2a
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.GoodFactor

theorem P2M_GlobalTheory_RawLift_GoodFactor_mt_mul__4dc39f83f555 {D : D7} (V : HSp D) (a b : GA D V) : mt V (a * b) = mt V a * mt V b := by sorry

alias «GlobalTheory».«RawLift».«GoodFactor».«mt_mul'» := P2M_GlobalTheory_RawLift_GoodFactor_mt_mul__4dc39f83f555
