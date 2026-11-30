-- Prove2me | Theorems.hex_0e.hex_2a.Thm_GlobalTheory_FinGL_PosOne_edgeSum_split
-- name    : GlobalTheory.FinGL.PosOne.edgeSum_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:48.019231+00:00
-- url     : https://prove2.me/theorems/0e2a1dd2-b2b6-5e4e-957e-9cd4b5a07106
-- title:
--   Pos One: edge Sum split
-- statement:
--   The Pos One construction uses the edge Sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean#L232-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean#L232-L261

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspaceStatement
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.PosOne
open GlobalTheory.FinGL Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.PosOne.edgeSum_split {k : ℕ} (h : k + 1 ≤ r) (g : tailUnip F r k) (E : Fin r → Fin r → Prop) [DecidableRel E]
    (E' : Fin (k + 1) → Fin (k + 1) → Prop) [DecidableRel E']
    (h1 : ∀ a b, E' a b ↔ E (Fin.castLE h a) (Fin.castLE h b))
    (h2 : ∀ a b, E a b → b.val = a.val + 1) (h3 : ∀ a b, tailEdge k a b → E a b) :
    edgeSum E (g : GL (Fin r) F) =
      edgeSum (tailEdge k) (g : GL (Fin r) F) + edgeSum E' (corner h g : GL (Fin (k + 1)) F) := by sorry
