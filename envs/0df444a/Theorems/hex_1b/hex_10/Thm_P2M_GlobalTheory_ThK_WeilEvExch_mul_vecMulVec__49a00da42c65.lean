-- Prove2me | Theorems.hex_1b.hex_10.Thm_P2M_GlobalTheory_ThK_WeilEvExch_mul_vecMulVec__49a00da42c65
-- name    : P2M_GlobalTheory_ThK_WeilEvExch_mul_vecMulVec__49a00da42c65
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:46:19.532432+00:00
-- url     : https://prove2.me/theorems/1b10cedd-7916-54da-8041-7c3288be507f
-- title:
--   P2 M Global Theory Th K Weil Ev Exch mul vec Mul Vec  49a00da42c65: P2 M Global Theory Th K Weil Ev Exch mul vec Mul Vec  49a00da42c65
-- statement:
--   The P2 M Global Theory Th K Weil Ev Exch mul vec Mul Vec  49a00da42c65 construction uses the P2 M Global Theory Th K Weil Ev Exch mul vec Mul Vec  49a00da42c65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationTriplePeriodCaseA.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationTriplePeriodCaseA.lean#L41-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_c0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseA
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.WeilEvExch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ThK_WeilEvExch_mul_vecMulVec__49a00da42c65 {R : Type} [CommRing R] {k l p : ℕ} (A : Matrix (Fin l) (Fin k) R)
    (a : Fin k → R) (b : Fin p → R) : A * Matrix.vecMulVec a b = Matrix.vecMulVec (A *ᵥ a) b := by sorry

alias «GlobalTheory».«ThK».«WeilEvExch».«mul_vecMulVec'» := P2M_GlobalTheory_ThK_WeilEvExch_mul_vecMulVec__49a00da42c65
