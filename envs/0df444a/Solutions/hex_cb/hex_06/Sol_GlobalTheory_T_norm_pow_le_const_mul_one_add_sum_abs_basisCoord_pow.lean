-- Prove2me | solution 1 for GlobalTheory.T.norm_pow_le_const_mul_one_add_sum_abs_basisCoord_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:29:35.828381+00:00
-- url     : https://prove2.me/submissions/77ed6774-f49e-41b9-b8ea-93fda998feb0

import Mathlib
import Definitions.hex_8b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPowLeConstMulOneAddSumAbsBasisCoordPow
import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPowLeConstMulOneAddSumAbsBasisCoordPowStatement
import Theorems.hex_51.hex_be.Thm_GlobalTheory_norm_pow_le_const_mul_one_add_sum_abs_coord_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type) [Fintype ι] (b : Module.Basis ι ℝ E) (i : ℕ),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E, ‖x‖ ^ i ≤ K * (1 + ∑ c, |b.coord c x| ^ i) := by
  first | exact @GlobalTheory.norm_pow_le_const_mul_one_add_sum_abs_coord_pow | exact GlobalTheory.norm_pow_le_const_mul_one_add_sum_abs_coord_pow | (intros; apply GlobalTheory.norm_pow_le_const_mul_one_add_sum_abs_coord_pow <;> assumption)
end _root_.GlobalTheory.T
