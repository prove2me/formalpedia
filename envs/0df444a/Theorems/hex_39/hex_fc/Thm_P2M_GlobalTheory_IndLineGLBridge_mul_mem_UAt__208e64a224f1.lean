-- Prove2me | Theorems.hex_39.hex_fc.Thm_P2M_GlobalTheory_IndLineGLBridge_mul_mem_UAt__208e64a224f1
-- name    : P2M_GlobalTheory_IndLineGLBridge_mul_mem_UAt__208e64a224f1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:46.647504+00:00
-- url     : https://prove2.me/theorems/39fcb04f-f58c-5c3a-8e70-175512940004
-- title:
--   P2 M Global Theory Ind Line GLBridge mul mem UAt  208e64a224f1: P2 M Global Theory Ind Line GLBridge mul mem UAt  208e64a224f1
-- statement:
--   The P2 M Global Theory Ind Line GLBridge mul mem UAt  208e64a224f1 construction uses the P2 M Global Theory Ind Line GLBridge mul mem UAt  208e64a224f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaUnfolding.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaUnfolding.lean#L26-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_df.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalInducedSpaceIsoStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_ec.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalEqOfMatrixMapEqStatement
import Definitions.hex_2a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepExistsLocalComponentStatement
import Definitions.hex_e6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAFirstStatement
import Definitions.hex_01.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaUnfolding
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped GlobalTheory.IndLineGL
noncomputable section
open GlobalTheory GlobalTheory.IndLineGLBridge

theorem P2M_GlobalTheory_IndLineGLBridge_mul_mem_UAt__208e64a224f1 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n : ℕ} {Y : Spc F E n} {R : Type} [Zero R] {ev : AF F → R} {g h : UA σ Y.J}
    (hg : g ∈ UAt σ Y ev) (hh : h ∈ UAt σ Y ev) : g * h ∈ UAt σ Y ev := by sorry

alias «GlobalTheory».«IndLineGLBridge».«mul_mem_UAt'» := P2M_GlobalTheory_IndLineGLBridge_mul_mem_UAt__208e64a224f1
