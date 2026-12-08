-- Prove2me | solution 3 for GlobalTheory.PrimeIdemExists.cA_incA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:28:00.624489+00:00
-- url     : https://prove2.me/submissions/91db5d07-4f2f-4c5e-a579-693a10826f6c

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_e8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmConjugationOnPrimesProperties
import Definitions.hex_6a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmExtensionAdelesStandardModelDictionaryStatement
import Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdeleIdemPrimeCriterion
import Definitions.hex_38.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPrimeIdempotentCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Complex Classical HeckeCharacterZeroLocus.ThmBIn
open scoped TensorProduct ContDiff nonZeroDivisors
open GlobalTheory GlobalTheory.PrimeIdemExists
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (x : E) :
    cA σ (incA F E x) = incA F E (σ x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold incA; first | rfl | ring | abel | norm_num | simp_all | grind)
