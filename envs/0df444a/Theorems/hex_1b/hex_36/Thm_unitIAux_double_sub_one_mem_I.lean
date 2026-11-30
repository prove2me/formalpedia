-- Prove2me | Theorems.hex_1b.hex_36.Thm_unitIAux_double_sub_one_mem_I
-- name    : unitIAux.double_sub_one_mem_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:22.135752+00:00
-- url     : https://prove2.me/theorems/1b364d17-6b0d-5d47-bb20-e711bdef2000
-- title:
--   unit IAux: double sub one mem I
-- statement:
--   The unit IAux construction uses the double sub one mem I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L29-L35
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/unit_interval_aux.lean#L29-L35

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux
set_option autoImplicit true
open scoped unitInterval
open unitIAux

theorem unitIAux.double_sub_one_mem_I {t : I} (ht : (2⁻¹ : ℝ) ≤ ↑t) : 2 * (t : ℝ) - 1 ∈ I := by sorry
