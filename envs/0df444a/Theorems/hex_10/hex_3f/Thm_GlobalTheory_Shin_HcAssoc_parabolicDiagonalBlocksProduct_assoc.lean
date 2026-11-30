-- Prove2me | Theorems.hex_10.hex_3f.Thm_GlobalTheory_Shin_HcAssoc_parabolicDiagonalBlocksProduct_assoc
-- name    : GlobalTheory.Shin.HcAssoc.parabolicDiagonalBlocksProduct_assoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:38:16.399457+00:00
-- url     : https://prove2.me/theorems/103fd81f-711b-455c-a8d5-44c5166224b6
-- title:
--   Hc Assoc: parabolic Diagonal Blocks Product assoc
-- statement:
--   The Hc Assoc construction uses the parabolic Diagonal Blocks Product assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L209-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L209-L251

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcAssoc.parabolicDiagonalBlocksProduct_assoc {a b c n : ℕ} (hn : n = a + b + c) (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ)
    (γ : GL (Fin c) F → ℂ) (z : GL (Fin n) F) :
    blk0 (a + b) c (blk0 a b α β (a + b)) γ n z = blk0 a (b + c) α (blk0 b c β γ (b + c)) n z := by sorry
