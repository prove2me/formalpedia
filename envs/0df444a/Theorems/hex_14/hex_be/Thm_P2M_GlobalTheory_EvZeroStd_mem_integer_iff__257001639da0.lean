-- Prove2me | Theorems.hex_14.hex_be.Thm_P2M_GlobalTheory_EvZeroStd_mem_integer_iff__257001639da0
-- name    : P2M_GlobalTheory_EvZeroStd_mem_integer_iff__257001639da0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:41.717551+00:00
-- url     : https://prove2.me/theorems/14be8c07-0b42-5609-ae88-ce3ac963b3ca
-- title:
--   P2 M Global Theory Ev Zero Std mem integer iff  257001639da0: P2 M Global Theory Ev Zero Std mem integer iff  257001639da0
-- statement:
--   The P2 M Global Theory Ev Zero Std mem integer iff  257001639da0 construction uses the P2 M Global Theory Ev Zero Std mem integer iff  257001639da0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigASecond.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigASecond.lean#L44-L49

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplitStatement
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardResidueFieldOfRingEquivAdicCompletion
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_36.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingEvaluationCompatibleStatement
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleThetaLiftStatement
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlipMatchSurjectiveStatement
import Definitions.hex_38.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwineStatement
import Definitions.hex_12.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigASecond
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EvZeroStd

theorem P2M_GlobalTheory_EvZeroStd_mem_integer_iff__257001639da0 {F : Type} [Field F] [NumberField F] (v : Pl F) (a : Fv F v) :
    a ∈ 𝒪[Fv F v] ↔ a ∈ v.adicCompletionIntegers F := by sorry

alias «GlobalTheory».«EvZeroStd».«mem_integer_iff'» := P2M_GlobalTheory_EvZeroStd_mem_integer_iff__257001639da0
