-- Prove2me | Theorems.hex_45.hex_fa.Thm_GlobalTheory_T_rank_eq_of_mulVec_through_first_block
-- name    : GlobalTheory.T.rank_eq_of_mulVec_through_first_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:47:24.576699+00:00
-- url     : https://prove2.me/theorems/45fa8494-b266-55b0-b363-1e7bff9125d8
-- title:
--   T: rank eq of mul Vec through first block
-- statement:
--   The T construction uses the rank eq of mul Vec through first block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankEqOfActsThroughFirstBlockStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankEqOfActsThroughFirstBlockStatement.lean#L7-L8

import Mathlib
import Definitions.hex_70.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankEqOfActsThroughFirstBlock
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_b9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankEqOfActsThroughFirstBlockStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_eq_of_mulVec_through_first_block : ∀ {K : Type} [Field K] {n r t : ℕ} (e : (Fin n → K) ≃ₗ[K] ((Fin r → K) × (Fin t → K))) (F : Matrix (Fin n) (Fin n) K) (ε : Matrix (Fin r) (Fin r) K), (∀ u, e (F.mulVec u) = (ε.mulVec (e u).1, 0)) → F.rank = ε.rank := by sorry
