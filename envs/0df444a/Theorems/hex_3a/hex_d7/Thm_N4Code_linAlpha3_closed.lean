-- Prove2me | Theorems.hex_3a.hex_d7.Thm_N4Code_linAlpha3_closed
-- name    : N4Code.linAlpha3_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:32.34077+00:00
-- url     : https://prove2.me/theorems/3ad784fa-b0ab-534c-b29c-7c790647d3f2
-- title:
--   N4 Code: lin Alpha3 closed
-- statement:
--   Closed form of α³(d+1) for the linear 3 → 5 change (paper eq. cli3).
--   With the case-3 parity `n5+n6 = 2k`, `n3+n6 = 2m+1` and
--   `n5 ≤ min n3 n6`, the exact summation range from eq. cli7 is
--   `d+1−m ≤ w5 ≤ n5+m−d−1` (the paper writes `d−(n3+n6−3)/2 … n5−d+(n3+n6−3)/2`,
--   which differs by one — see CompanionNote).  The hypothesis `hkd : k ≤ d` is
--   the paper's case split: α³(d) = 0 when d < (n5+n6)/2, so eq. cli3 is only
--   applied for d ≥ (n5+n6)/2 (where the binomial `(n3−1).choose (d−k)` has a
--   non-vanishing w3 index).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3954-L4139
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3954-L4139

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linAlpha3_closed {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hge : 2 * (d + 1) ≥ n3 + n5) (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3)
    (hmd : m ≤ d + 1) (hln : d + 1 ≤ n5 + m) (hkd : k ≤ d) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) =
      2 * (∑ w5 ∈ Finset.Icc (d + 1 - m) (n5 + m - (d + 1)),
        Nat.choose (n3 - 1) (d - k) *
          (Nat.choose n5 w5 * Nat.choose n6 (k - w5))) := by sorry
