-- Prove2me | Theorems.hex_0d.hex_1b.Thm_DeletionCode_SignedSupport_no_common_rule_gram
-- name    : DeletionCode.SignedSupport.no_common_rule_gram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T05:18:17.367888+00:00
-- url     : https://prove2.me/theorems/0d1b0ca5-fa26-43fd-b8e8-8040aa99ad94
-- title:
--   Signed Support: no common rule gram
-- statement:
--   The Signed Support construction uses the no common rule gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/SignedSupport.lean#L195-L204
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/SignedSupport.lean#L195-L204

import Definitions.hex_00.hex_21.Def_DeletionCode_SupportComponents
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Definitions.hex_cb.hex_a9.Def_DeletionCode_SignedSupport
set_option autoImplicit true
open DeletionCode DeletionCode.SignedSupport
open Windows RootSelection
open scoped BigOperators

theorem DeletionCode.SignedSupport.no_common_rule_gram {B : Type*} (F : Family B) (L : ℕ) (S : Finset B)
    (hdis : VertexDisjointOn F L S) (a b : B) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (g : Gram L) (hga : HasGram F L a g) (hgb : HasGram F L b g) :
    False := by sorry
