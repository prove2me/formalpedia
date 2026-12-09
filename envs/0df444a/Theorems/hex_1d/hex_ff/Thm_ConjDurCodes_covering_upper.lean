-- Prove2me | Theorems.hex_1d.hex_ff.Thm_ConjDurCodes_covering_upper
-- name    : ConjDurCodes.covering_upper
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:11:26.869037+00:00
-- url     : https://prove2.me/theorems/1dfff248-2f33-5bf0-a48a-3de3c53e223c
-- title:
--   Covering Upper
-- statement:
--   Milestone `covering_upper` on the attack path toward the goal theorem `ConjDurCodes.covering_radius_two`. ## Target
--
--   For every $m \ge 3$, every syndrome is realized by a pattern of weight at most $2$, and some syndrome requires weight exactly $2$.
-- source:
--   CONJECTURA hard-target portfolio; see mission description

import Definitions.hex_1f.hex_ba.Def_conj_dur_codes

namespace ConjDurCodes
theorem covering_upper (m : Nat) (hm : 3 ≤ m)
    (s : Fin (m + 1) → ZMod 2) :
    ∃ p : Fin (2 ^ m) → Bool, weight m p ≤ 2 ∧ syndrome m p = s := by
  sorry
end ConjDurCodes
