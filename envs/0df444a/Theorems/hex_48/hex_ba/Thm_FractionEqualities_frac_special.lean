-- Prove2me | Theorems.hex_48.hex_ba.Thm_FractionEqualities_frac_special
-- name    : FractionEqualities.frac_special
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:10:26.018898+00:00
-- url     : https://prove2.me/theorems/48ba6186-17df-5a5e-b6f3-a6bb42989f94
-- title:
--   Fraction Equalities: frac special
-- statement:
--   The Fraction Equalities construction uses the frac special property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L23-L27
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L23-L27

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
set_option autoImplicit true
open FractionEqualities

theorem FractionEqualities.frac_special {a b c : ℝ} (hbc : b ≠ c) (hc : c + 1 ≠ 0) :
    (a + (b + 1)) / (c + 1) = (1 - (b + 1) / (c + 1)) * (a / (c - b)) + (b + 1) / (c + 1) := by sorry
