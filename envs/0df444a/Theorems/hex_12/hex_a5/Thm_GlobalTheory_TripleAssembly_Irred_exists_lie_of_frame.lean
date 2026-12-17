-- Prove2me | Theorems.hex_12.hex_a5.Thm_GlobalTheory_TripleAssembly_Irred_exists_lie_of_frame
-- name    : GlobalTheory.TripleAssembly.Irred.exists_lie_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:55:06.604226+00:00
-- url     : https://prove2.me/theorems/12a5dc53-52ae-53cb-a2bc-c5b0ebe7be31
-- title:
--   Irred: exists lie of frame
-- statement:
--   The Irred construction uses the exists lie of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilGlobalFactor.lean#L151-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilGlobalFactor.lean#L151-L221

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawFramesWeilEquivalence
import Definitions.hex_74.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilArchimedeanFactorStatement
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilUnramifiedFactorStatement
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsArchimedeanIdentityStatement
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIrreducibleOfCountableDimensionIrreducibleStatement
import Definitions.hex_e6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorProductIrreducibleCountableDimenStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankSchwartzBruhatAdicCompletionPiLeAleph0Statement
import Definitions.hex_b6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelStandardCharacterStatement
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParamSubgroupTransposeGramLieAt
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_e8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchimedeanCharExponentsConjOfHasInfExp
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_65.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilGlobalFactor
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TripleAssembly GlobalTheory.TripleAssembly.Irred
open scoped Matrix
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealLift.OneParam

theorem GlobalTheory.TripleAssembly.Irred.exists_lie_of_frame {k d r s : ℕ} (e : Fin k ≃ Fin d) (H : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (hc : c ≠ 0)
    (C : Matrix (Fin k) (Ix r s) ℂ) (hC : IsFrame (c • (Hᴴ).submatrix e e) C) (Z : Mat r s) (hZ : Z ∈ upq r s) :
    ∃ Y : Matrix (Fin d) (Fin d) ℂ, Yᴴ * H + H * Y = 0 ∧
      ∀ t : ℝ, ((NormedSpace.exp (t • Y)).map (starRingEnd ℂ)).submatrix e e * C = C * NormedSpace.exp (t • Z) := by sorry
