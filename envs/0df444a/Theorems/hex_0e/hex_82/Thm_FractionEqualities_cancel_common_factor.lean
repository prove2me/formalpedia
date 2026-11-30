-- Prove2me | Theorems.hex_0e.hex_82.Thm_FractionEqualities_cancel_common_factor
-- name    : FractionEqualities.cancel_common_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:10:30.88358+00:00
-- url     : https://prove2.me/theorems/0e82cca8-0089-53e5-ba74-1f046fcdf5fd
-- title:
--   Fraction Equalities: cancel common factor
-- statement:
--   For any `i n : ℕ` with `i > 0` and `i ≤ (n + 1) * i`, we have that `1 / (n + 1) = i / ((n + 1) * i)`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L32-L43
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L32-L43

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
set_option autoImplicit true
open FractionEqualities

theorem FractionEqualities.cancel_common_factor {i n : ℕ} (i_pos : 0 < i) (hi_n : (i - 1).succ ≤ ((n+1) * i - 1).succ) :
    Fraction.ofPos (Nat.succ_pos n) = Fraction (Nat.succ_pos _) hi_n := by sorry
