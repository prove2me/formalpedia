-- Prove2me | Theorems.hex_45.hex_cb.Thm_P2M_GlobalTheory_FockEmbExp_exp_reindex__b5240202000d
-- name    : P2M_GlobalTheory_FockEmbExp_exp_reindex__b5240202000d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:29.44447+00:00
-- url     : https://prove2.me/theorems/45cb6434-fbe4-54ab-a8d2-d7a4a8ca8929
-- title:
--   P2 M Global Theory Fock Emb Exp exp reindex  b5240202000d: P2 M Global Theory Fock Emb Exp exp reindex  b5240202000d
-- statement:
--   The P2 M Global Theory Fock Emb Exp exp reindex  b5240202000d construction uses the P2 M Global Theory Fock Emb Exp exp reindex  b5240202000d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDerivedActionsTensorMembers.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDerivedActionsTensorMembers.lean#L43-L47

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockEmbExp
open Formalism.BasicNotions.TH Matrix
open scoped Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem P2M_GlobalTheory_FockEmbExp_exp_reindex__b5240202000d (e : m ≃ n) (X : Matrix m m ℂ) :
    NormedSpace.exp (Matrix.reindex e e X) = Matrix.reindex e e (NormedSpace.exp X) := by sorry

alias «GlobalTheory».«FockEmbExp».«exp_reindex'» := P2M_GlobalTheory_FockEmbExp_exp_reindex__b5240202000d
