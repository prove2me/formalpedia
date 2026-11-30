-- Prove2me | solution 1 for GlobalTheory.T.exists_sl2_mul_eq_of_coprime_det_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:34:26.00024+00:00
-- url     : https://prove2.me/submissions/e0c8cf35-ce74-4f2a-b152-592dc98a469d

import Mathlib
import Definitions.hex_14.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUnique
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Theorems.hex_b1.hex_42.Thm_GlobalTheory_sl2_right_factor_of_coprime_factorizations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.StabHecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (a c : ℤ), IsCoprime a c → c ≠ 0 → ∀ (y y' β β' : Matrix (Fin 2) (Fin 2) ℤ), y.det = a → y'.det = a → β.det = c → β'.det = c → y * β = y' * β' → ∃ g : SL(2, ℤ), (g : Matrix (Fin 2) (Fin 2) ℤ) * β = β' := by
  first | exact @GlobalTheory.sl2_right_factor_of_coprime_factorizations | exact GlobalTheory.sl2_right_factor_of_coprime_factorizations | (intros; apply GlobalTheory.sl2_right_factor_of_coprime_factorizations <;> assumption)
end _root_.GlobalTheory.T
