-- Prove2me | Theorems.hex_12.hex_d9.Thm_GlobalTheory_EtC_TwMul_tw_mul_isTensor
-- name    : GlobalTheory.EtC.TwMul.tw_mul_isTensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:40:04.974356+00:00
-- url     : https://prove2.me/theorems/12d97f92-b1e8-51d1-b484-b99ba86d392c
-- title:
--   Tw Mul: tw mul is Tensor
-- statement:
--   The Tw Mul construction uses the tw mul is Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulIsTensorPairing.lean#L22-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulIsTensorPairing.lean#L22-L47

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairingStatement
import Definitions.hex_94.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalPropertyStatement
import Definitions.hex_ef.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroTensorOfDegreeZeroComplexesStatement
import Definitions.hex_13.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistGeneratorTmulOrderLocallyStatement
import Definitions.hex_9a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateTwistMulDegreeZeroHomStatement
import Definitions.hex_28.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallySurjectiveStatement
import Definitions.hex_bf.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallyInjectiveStatement
import Definitions.hex_8e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorOfCompatIsIsoTargetStatement
import Definitions.hex_77.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulIsTensorPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TwMul

theorem GlobalTheory.EtC.TwMul.tw_mul_isTensor : ∀ (q : ℕ) [NeZero q] (i j k : ℤ), i + j = k → ∃ μ : Pair (sgl (tw q i)) (sgl (tw q j)) (sgl (tw q k)), μ.IsTensor ∧ ∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)), μ.mul U 0 0 0 (add_zero 0) (Sec.map (sglι _) (twGen i ζ)) (Sec.map (sglι _) (twGen j ζ)) = Sec.map (sglι _) (twGen k ζ) := by sorry
