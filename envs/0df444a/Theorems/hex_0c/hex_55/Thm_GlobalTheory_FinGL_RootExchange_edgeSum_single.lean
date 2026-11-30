-- Prove2me | Theorems.hex_0c.hex_55.Thm_GlobalTheory_FinGL_RootExchange_edgeSum_single
-- name    : GlobalTheory.FinGL.RootExchange.edgeSum_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:45.832023+00:00
-- url     : https://prove2.me/theorems/0c556495-138a-5047-b82e-71fae3d50131
-- title:
--   Root Exchange: edge Sum single
-- statement:
--   The Root Exchange construction uses the edge Sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L181-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L181-L196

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

theorem GlobalTheory.FinGL.RootExchange.edgeSum_single (Ed : Fin r → Fin r → Prop) [DecidableRel Ed] (g : GL (Fin r) F) {p q : Fin r} (h : Ed p q)
    (h0 : ∀ i j, Ed i j → (i ≠ p ∨ j ≠ q) → (g : Matrix (Fin r) (Fin r) F) i j = 0) :
    edgeSum Ed g = (g : Matrix (Fin r) (Fin r) F) p q := by sorry
