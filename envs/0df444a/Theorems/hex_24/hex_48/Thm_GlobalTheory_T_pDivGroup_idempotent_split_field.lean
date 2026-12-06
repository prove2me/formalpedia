-- Prove2me | Theorems.hex_24.hex_48.Thm_GlobalTheory_T_pDivGroup_idempotent_split_field
-- name    : GlobalTheory.T.pDivGroup_idempotent_split_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:22.42767+00:00
-- url     : https://prove2.me/theorems/24486904-b406-5e71-9c13-5def7016868c
-- title:
--   T: p Div Group idempotent split field
-- statement:
--   The T construction uses the p Div Group idempotent split field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIdempotentSplitFieldStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIdempotentSplitFieldStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIdempotentSplitField
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_74.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIdempotentSplitFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pDivGroup_idempotent_split_field : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (G : PDivGroup p k) (u v : G ⟶ G), u + v = 𝟙 G → u ≫ v = 0 → v ≫ u = 0 → ∃ (K : PDivGroup p k) (i : K ⟶ G) (q : G ⟶ K), i ≫ q = 𝟙 K ∧ q ≫ i = v ∧ ∀ n : ℕ, Function.Surjective (i.app n) ∧ RingHom.ker (i.app n) = kerIdeal (u.app n) := by sorry
