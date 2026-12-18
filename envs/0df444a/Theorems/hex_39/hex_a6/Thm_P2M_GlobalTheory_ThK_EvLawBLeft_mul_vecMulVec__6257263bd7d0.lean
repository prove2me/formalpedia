-- Prove2me | Theorems.hex_39.hex_a6.Thm_P2M_GlobalTheory_ThK_EvLawBLeft_mul_vecMulVec__6257263bd7d0
-- name    : P2M_GlobalTheory_ThK_EvLawBLeft_mul_vecMulVec__6257263bd7d0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:52:01.775484+00:00
-- url     : https://prove2.me/theorems/39a6277f-a47c-514c-98e5-0ceccf31fcf1
-- title:
--   P2 M Global Theory Th K Ev Law BLeft mul vec Mul Vec  6257263bd7d0: P2 M Global Theory Th K Ev Law BLeft mul vec Mul Vec  6257263bd7d0
-- statement:
--   The P2 M Global Theory Th K Ev Law BLeft mul vec Mul Vec  6257263bd7d0 construction uses the P2 M Global Theory Th K Ev Law BLeft mul vec Mul Vec  6257263bd7d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalEigenTriple.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalEigenTriple.lean#L28-L32

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFirstVariableStatement
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleEvaluationCompatibleStatement
import Definitions.hex_ad.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairPlaneDescent
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulSumEqZeroOfPureTensorFunctionZero
import Definitions.hex_37.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriple
import Theorems.hex_2c.hex_b0.Thm_P2M_GlobalTheory_ArchSchB_mul_vecMulVec__23e9016ca5f2
import Theorems.hex_c9.hex_92.Thm_P2M_GlobalTheory_DoubledPlaneEmb_mul_vecMulVec__e03458c67f6e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvLawBLeft

theorem P2M_GlobalTheory_ThK_EvLawBLeft_mul_vecMulVec__6257263bd7d0 {R : Type} [CommRing R] {k l p : ℕ} (A : Matrix (Fin k) (Fin l) R) (y : Fin l → R) (w : Fin p → R) :
    A * Matrix.vecMulVec y w = Matrix.vecMulVec (A *ᵥ y) w := by sorry

alias «GlobalTheory».«ThK».«EvLawBLeft».«mul_vecMulVec'» := P2M_GlobalTheory_ThK_EvLawBLeft_mul_vecMulVec__6257263bd7d0
