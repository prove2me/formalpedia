-- Prove2me | Theorems.hex_2c.hex_08.Thm_NUS_Bernoulli_reindexOutcome_update
-- name    : NUS.Bernoulli.reindexOutcome_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:30:32.077225+00:00
-- url     : https://prove2.me/theorems/2c086d3a-d637-4397-a45e-299c87e1576f
-- title:
--   Bernoulli: reindex Outcome update
-- statement:
--   The Bernoulli construction uses the reindex Outcome update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L117-L126
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L117-L126

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.reindexOutcome_update {a b : Type*} [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (w : b → Bool) (t : a) :
    reindexOutcome e (Function.update w (e t) false) =
      Function.update (reindexOutcome e w) t false := by sorry
