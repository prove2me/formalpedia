-- Prove2me | Theorems.hex_07.hex_30.Thm_NUS_Bernoulli_wt_merge
-- name    : NUS.Bernoulli.wt_merge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:41:28.466913+00:00
-- url     : https://prove2.me/theorems/07304408-910d-4bf8-a83c-0becec451f6c
-- title:
--   Bernoulli: wt merge
-- statement:
--   The Bernoulli construction uses the wt merge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L370-L378
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L370-L378

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem NUS.Bernoulli.wt_merge (θ : ℝ) (p : ι → Prop) [DecidablePred p]
    (a : {i // p i} → Bool) (b : {i // ¬ p i} → Bool) :
    wt θ (merge p a b) = wt θ a * wt θ b := by sorry
