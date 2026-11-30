-- Prove2me | Theorems.hex_09.hex_b0.Thm_GlobalTheory_T_diagonalBlocks_twistedConj_blockUpperTriangular
-- name    : GlobalTheory.T.diagonalBlocks_twistedConj_blockUpperTriangular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:33:57.05239+00:00
-- url     : https://prove2.me/theorems/09b0651f-c2a0-5980-b406-f38ec3527b9e
-- title:
--   T: diagonal Blocks twisted Conj block Upper Triangular
-- statement:
--   The T construction uses the diagonal Blocks twisted Conj block Upper Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlocksTwistedConjBlockUpperTriangularStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlocksTwistedConjBlockUpperTriangularStatement.lean#L8-L9

import Mathlib
import Definitions.hex_61.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlocksTwistedConjBlockUpperTriangular
import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlocksTwistedConjBlockUpperTriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonalBlocks_twistedConj_blockUpperTriangular : ∀ (F : Type) [Field F] (t : F →+* F) (a b n : ℕ), n = a + b → ∀ (p x : GL (Fin n) F), InPar a p → InPar a x → tlG a (p⁻¹ * x * gal t n p) = (tlG a p)⁻¹ * tlG a x * gal t a (tlG a p) ∧ brG a b (p⁻¹ * x * gal t n p) = (brG a b p)⁻¹ * brG a b x * gal t b (brG a b p) := by sorry
