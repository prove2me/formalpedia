-- Prove2me | Theorems.hex_32.hex_cc.Thm_GlobalTheory_TensorScalarOne_det_emb
-- name    : GlobalTheory.TensorScalarOne.det_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:42:13.544943+00:00
-- url     : https://prove2.me/theorems/32cccbf1-65c7-5ac6-8d2b-b912bc39a0fb
-- title:
--   Tensor Scalar One: det emb
-- statement:
--   The Tensor Scalar One construction uses the det emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilTensorRuleScalarEqOne.lean#L146-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilTensorRuleScalarEqOne.lean#L146-L159

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_5d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepOrthogonalSumEqUnitSmulProductStatement
import Definitions.hex_f7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionalInvarianceProductStatement
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_52.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilTensorRuleScalarEqOne
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.TensorScalarOne

theorem GlobalTheory.TensorScalarOne.det_emb {D : D7} {S A B : HSp D} (o : OrthDec S A B) (a : GA D A) (b : GA D B) :
    (Formalism.L2.Theta.mt S (o.emb (a, b))).det = (Formalism.L2.Theta.mt A a).det * (Formalism.L2.Theta.mt B b).det := by sorry
