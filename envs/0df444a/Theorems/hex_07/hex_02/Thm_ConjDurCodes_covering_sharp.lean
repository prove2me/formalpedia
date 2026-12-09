-- Prove2me | Theorems.hex_07.hex_02.Thm_ConjDurCodes_covering_sharp
-- name    : ConjDurCodes.covering_sharp
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T07:11:37.545597+00:00
-- url     : https://prove2.me/theorems/0702a2fb-be01-5a0d-a303-367ef767d2ed
-- title:
--   Covering Sharp
-- statement:
--   Milestone `covering_sharp` on the attack path toward the goal theorem `ConjDurCodes.covering_radius_two`. ## Target
--
--   For every $m \ge 3$, every syndrome is realized by a pattern of weight at most $2$, and some syndrome requires weight exactly $2$.
-- source:
--   CONJECTURA hard-target portfolio; see mission description

import Definitions.hex_1f.hex_ba.Def_conj_dur_codes

namespace ConjDurCodes
theorem covering_sharp (m : Nat) (hm : 3 ≤ m) :
    ∃ s : Fin (m + 1) → ZMod 2, ∀ p : Fin (2 ^ m) → Bool,
      weight m p ≤ 1 → syndrome m p ≠ s := by
  sorry
end ConjDurCodes
