-- Prove2me | Theorems.hex_34.hex_fc.Thm_GlobalTheory_T_blockGLHom_conj_permMatrix_of_blocks_match
-- name    : GlobalTheory.T.blockGLHom_conj_permMatrix_of_blocks_match
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:22:47.835962+00:00
-- url     : https://prove2.me/theorems/34fc2026-3544-5023-8932-6fb55a17287b
-- title:
--   T: block GLHom conj perm Matrix of blocks match
-- statement:
--   The T construction uses the block GLHom conj perm Matrix of blocks match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGLHomConjPermMatrixOfBlocksMatchStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGLHomConjPermMatrixOfBlocksMatchStatement.lean#L8-L9

import Mathlib
import Definitions.hex_15.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGLHomConjPermMatrixOfBlocksMatch
import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGLHomConjPermMatrixOfBlocksMatchStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.blockGLHom_conj_permMatrix_of_blocks_match : ∀ (F : Type) [Field F] (r : ℕ) (b b' : Fin r → ℕ) (w : Equiv.Perm (Fin r)), (∀ i j : Fin r, b i = b j ↔ b' (w i) = b' (w j)) → ∀ i : Fin r, (block b (b i)).card = (block b' (b' (w i))).card ∧ ∀ (d : ℕ) (h : (block b (b i)).card = d) (h' : (block b' (b' (w i))).card = d), ∃ π : GL (Fin d) F, ∀ g : GL (Fin d) F, (blockHom F b' (b' (w i)) h' (π * g * π⁻¹) : GL (Fin r) F) * permGL F w = permGL F w * (blockHom F b (b i) h g : GL (Fin r) F) := by sorry
