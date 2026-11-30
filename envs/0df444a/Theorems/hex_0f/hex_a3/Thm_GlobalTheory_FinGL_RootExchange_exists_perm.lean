-- Prove2me | Theorems.hex_0f.hex_a3.Thm_GlobalTheory_FinGL_RootExchange_exists_perm
-- name    : GlobalTheory.FinGL.RootExchange.exists_perm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:52.411529+00:00
-- url     : https://prove2.me/theorems/0fa375ad-f5c4-5bfb-92b5-1161330f4ba7
-- title:
--   Root Exchange: exists perm
-- statement:
--   The Root Exchange construction uses the exists perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L146-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L146-L154

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.RootExchange.exists_perm (σ : Equiv.Perm (Fin r)) : ∃ w : GL (Fin r) F, ∀ (g : GL (Fin r) F) (i j : Fin r),
    ((w⁻¹ * g * w : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j = (g : Matrix (Fin r) (Fin r) F) (σ i) (σ j) := by sorry
