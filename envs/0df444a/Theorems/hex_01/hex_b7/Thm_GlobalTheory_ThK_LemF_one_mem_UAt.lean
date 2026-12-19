-- Prove2me | Theorems.hex_01.hex_b7.Thm_GlobalTheory_ThK_LemF_one_mem_UAt
-- name    : GlobalTheory.ThK.LemF.one_mem_UAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:34:31.098435+00:00
-- url     : https://prove2.me/theorems/01b760cd-b79b-5625-904e-d812946d0b65
-- title:
--   Lem F: one mem UAt
-- statement:
--   The Lem F construction uses the one mem UAt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdCommOne.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdCommOne.lean#L33-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Definitions.hex_92.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroLocalLawOfPrintsStatement
import Definitions.hex_b5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroInfiniteLawOfPrintsStatement
import Definitions.hex_0c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawSecondOfPrintsStatement
import Definitions.hex_d7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawFirstOfPrintsStatement
import Definitions.hex_82.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceSecondOfPrintsStatement
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceFirstOfPrintsStatement
import Definitions.hex_37.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceSecondOfPrintsStatement
import Definitions.hex_57.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfPrintsStatement
import Definitions.hex_86.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteInvarianceSecondOfPrintsStatement
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteInvarianceFirstOfPrintsStatement
import Definitions.hex_38.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdCommOne
import Theorems.hex_9a.hex_c7.Thm_GlobalTheory_LocalUnitSubgroupClosure_one_mem_UAt
import Theorems.hex_1b.hex_2f.Thm_GlobalTheory_SplitTransportPair_one_mem_UAt
import Theorems.hex_06.hex_8d.Thm_GlobalTheory_ThK_EvInvBPf_one_mem_UAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LemF.one_mem_UAt {n : ℕ} (X : Spc F E n) {R : Type} [Zero R] (ev : AF F → R) : (1 : UA σ X.J) ∈ UAt σ X ev := by sorry
