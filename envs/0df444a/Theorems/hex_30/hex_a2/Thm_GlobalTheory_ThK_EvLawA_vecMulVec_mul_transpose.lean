-- Prove2me | Theorems.hex_30.hex_a2.Thm_GlobalTheory_ThK_EvLawA_vecMulVec_mul_transpose
-- name    : GlobalTheory.ThK.EvLawA.vecMulVec_mul_transpose
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:39:49.992855+00:00
-- url     : https://prove2.me/theorems/30a25b38-b79d-5695-bcea-b69abf138804
-- title:
--   Ev Law A: vec Mul Vec mul transpose
-- statement:
--   The Ev Law A construction uses the vec Mul Vec mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingLeviTranslationIdentity.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingLeviTranslationIdentity.lean#L39-L43

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFirstVariableStatement
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_34.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEtaStatement
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentModelsStatement
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Theorems.hex_46.hex_5e.Thm_GlobalTheory_DblCompare_vecMulVec_mul_transpose
import Theorems.hex_f2.hex_5d.Thm_GlobalTheory_MixXDblInt_vecMulVec_mul_transpose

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvLawA

theorem GlobalTheory.ThK.EvLawA.vecMulVec_mul_transpose {R : Type} [CommRing R] {k l p : ℕ} (a : Fin k → R) (b : Fin p → R)
    (M : Matrix (Fin l) (Fin p) R) : Matrix.vecMulVec a b * Mᵀ = Matrix.vecMulVec a (M *ᵥ b) := by sorry
