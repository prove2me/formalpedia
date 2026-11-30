-- Prove2me | Theorems.hex_12.hex_02.Thm_NUS_mem_covSet
-- name    : NUS.mem_covSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:47:02.856626+00:00
-- url     : https://prove2.me/theorems/12022b09-f875-5761-b45d-d1bc896c9ce5
-- title:
--   NUS: mem cov Set
-- statement:
--   The NUS construction uses the mem cov Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L737-L740
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L737-L740

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]

theorem NUS.mem_covSet {R : Finset (Configuration V)} {v u : V} :
    u ∈ covSet R v ↔ ∃ c ∈ R, v ∈ c.τ ∧ c.j = u := by sorry
