-- Prove2me | solution 1 for GlobalTheory.T.finite_adele_clear_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:22:32.458901+00:00
-- url     : https://prove2.me/submissions/650fc4a5-38a8-447e-8f07-5352d9528aa9

import Mathlib
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleClearDenominator
import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_3e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleClearDenominatorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_8e.Thm_GlobalTheory_CMVal_IntMult_exists_mul_mem_hatO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)), c ≠ ⊥ → ∀ a : Af E, ∃ m : E, m ≠ 0 ∧ algebraMap E (Af E) m * a ∈ hatO c := by
  first | exact @GlobalTheory.CMVal.IntMult.exists_mul_mem_hatO | exact GlobalTheory.CMVal.IntMult.exists_mul_mem_hatO | (intros; apply GlobalTheory.CMVal.IntMult.exists_mul_mem_hatO <;> assumption)
end _root_.GlobalTheory.T
