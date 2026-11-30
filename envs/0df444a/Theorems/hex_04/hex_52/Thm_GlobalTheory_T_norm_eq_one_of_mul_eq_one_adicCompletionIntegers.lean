-- Prove2me | Theorems.hex_04.hex_52.Thm_GlobalTheory_T_norm_eq_one_of_mul_eq_one_adicCompletionIntegers
-- name    : GlobalTheory.T.norm_eq_one_of_mul_eq_one_adicCompletionIntegers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:45:22.33856+00:00
-- url     : https://prove2.me/theorems/0452273e-ca2a-5b00-8ec3-32a1812ac53a
-- title:
--   T: norm eq one of mul eq one adic Completion Integers
-- statement:
--   The T construction uses the norm eq one of mul eq one adic Completion Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdicCompletionIntegersNormEqOneOfMulEqOneStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdicCompletionIntegersNormEqOneOfMulEqOneStatement.lean#L9-L10

import Mathlib
import Definitions.hex_be.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdicCompletionIntegersNormEqOneOfMulEqOne
import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_27.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdicCompletionIntegersNormEqOneOfMulEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_eq_one_of_mul_eq_one_adicCompletionIntegers : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : v.adicCompletionIntegers F), x * y = 1 → ‖(x : Fv F v)‖ = 1 := by sorry
