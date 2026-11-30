-- Prove2me | Theorems.hex_05.hex_44.Thm_GlobalTheory_T_exists_integral_unimodular_mul_lowerTriangular_of_det_ne_zero
-- name    : GlobalTheory.T.exists_integral_unimodular_mul_lowerTriangular_of_det_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:28.697627+00:00
-- url     : https://prove2.me/theorems/054481b8-ecad-4c1a-90fd-f962232fccda
-- title:
--   T: exists integral unimodular mul lower Triangular of det ne zero
-- statement:
--   The T construction uses the exists integral unimodular mul lower Triangular of det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnimodularMulLowerTriangularOfDetNStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnimodularMulLowerTriangularOfDetNStatement.lean#L5-L6

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnimodularMulLowerTriangularOfDetN
import Mathlib
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnimodularMulLowerTriangularOfDetNStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_integral_unimodular_mul_lowerTriangular_of_det_ne_zero : ∀ (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F] [IsFractionRing V F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F), A.det ≠ 0 → ∃ k : Matrix (Fin n) (Fin n) V, IsUnit k.det ∧ ∀ i j, i < j → (k.map (algebraMap V F) * A) i j = 0 := by sorry
