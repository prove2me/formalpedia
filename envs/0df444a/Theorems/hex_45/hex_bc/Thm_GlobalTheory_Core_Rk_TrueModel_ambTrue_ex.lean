-- Prove2me | Theorems.hex_45.hex_bc.Thm_GlobalTheory_Core_Rk_TrueModel_ambTrue_ex
-- name    : GlobalTheory.Core.Rk.TrueModel.ambTrue_ex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:48:47.883339+00:00
-- url     : https://prove2.me/theorems/45bc70bd-ced5-59d5-9a66-30b21807c5f6
-- title:
--   True Model: amb True ex
-- statement:
--   The True Model construction uses the amb True ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/AmbIsTrueOfAmbTrue.lean#L126-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/AmbIsTrueOfAmbTrue.lean#L126-L210

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_89.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvLgCanonical
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Definitions.hex_6b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivHermitianFrameNormAtComplexPlaceStatement
import Definitions.hex_60.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroColumnsClassSumFormPosDefStatement
import Definitions.hex_e4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandInsStatement
import Definitions.hex_3d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFormsHermLatticeGoodAndComplexBasis
import Definitions.hex_a4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivStageStandIn
import Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCombOfMemClosureFinset
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_b9.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AmbIsTrueOfAmbTrue
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TrueModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
set_option maxHeartbeats 1600000

theorem GlobalTheory.Core.Rk.TrueModel.ambTrue_ex : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (hX : B.fields.Ok), ∀ (Z : TC.Later B (I.cols l)) (e : ∀ a : (I.cols l).Tup, MtCx I a ≃ₗ[ℂ] Z.W.Amb a), DefTrue I l hX Z.W e → ∃ A : AmbForm (I.rec7 l Z) (RowSide.sharp (I.rec7 l Z)), AmbTrue I l hX Z e A := by sorry
