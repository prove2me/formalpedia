-- Prove2me | Theorems.hex_2a.hex_5e.Thm_FractionEqualities_one_sub_frac
-- name    : FractionEqualities.one_sub_frac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:10:26.130793+00:00
-- url     : https://prove2.me/theorems/2a5e028a-d907-5837-9c91-36b95d7bc77b
-- title:
--   Fraction Equalities: one sub frac
-- statement:
--   The Fraction Equalities construction uses the one sub frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L19-L21
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L19-L21

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
set_option autoImplicit true
open FractionEqualities

theorem FractionEqualities.one_sub_frac {a b : ℝ} (hb : b + 1 ≠ 0) : (1 - (a + 1)/(b+1)) = (b - a) / (b + 1) := by sorry
