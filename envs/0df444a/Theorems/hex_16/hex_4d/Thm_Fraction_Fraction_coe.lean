-- Prove2me | Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
-- name    : Fraction.Fraction_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:07:53.079041+00:00
-- url     : https://prove2.me/theorems/164d1fa5-999b-5bcd-91f0-6d8d32262e87
-- title:
--   Fraction: Fraction coe
-- statement:
--   The Fraction construction uses the Fraction coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L28-L28
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L28-L28

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction

theorem Fraction.Fraction_coe {i n : ℕ} (hn : 0 < n) (hi : i ≤ n) : (Fraction hn hi : ℝ) = (i/n : ℝ) := by sorry

attribute [defeq] Fraction.Fraction_coe
