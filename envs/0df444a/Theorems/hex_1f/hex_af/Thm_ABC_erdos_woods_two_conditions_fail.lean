-- Prove2me | Theorems.hex_1f.hex_af.Thm_ABC_erdos_woods_two_conditions_fail
-- name    : ABC.erdos_woods_two_conditions_fail
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T09:19:32.923863+00:00
-- url     : https://prove2.me/theorems/1fafda41-1784-5505-9382-cafd05cab91a
-- title:
--   Erdos-Woods needs k >= 3: explicit counterexample for k = 2
-- statement:
--   The radical form of the Erdos-Woods conjecture needs at least three consecutive conditions: k = 2 is false. The counterexample a = 2, d = 6 has rad(2) = rad(8) = 2 and rad(3) = rad(9) = 3. (Indexed from i = 1 the smallest known counterexample is a = 74, d = 1140 with rad 75 = rad 1215 = 15 and rad 76 = rad 1216 = 38.) This matches Langevin's theorem that, assuming abc, k = 3 already suffices beyond an absolute constant.
-- source:
--   P. Erdos (counterexample for k = 2, quoted in Subburam-Thangadurai, Proc. Indian Acad. Sci. 125 (2015) 139-147); P. Langevin (1993).

import Mathlib

set_option autoImplicit false

namespace ABC

/-- **Two conditions do not suffice for Erdős–Woods.**

In the radical form of the conjecture (`∃ k ∀ a d`, `rad(a+i) = rad(a+d+i)` for `i < k`
forces `d = 0`), the value `k = 2` is false: `a = 2`, `d = 6` satisfies the radical equality
at both `i = 0` and `i = 1`, since `rad 2 = rad 8 = 2` and `rad 3 = rad 9 = 3`.

Hence any proof of the conjecture must use at least three consecutive conditions — matching
Langevin's theorem that, assuming abc, `k = 3` already suffices for all `a` beyond an absolute
constant.  (For the version indexed from `i = 1` the smallest known counterexample is
`a = 74`, `d = 1140`: `rad 75 = rad 1215 = 15` and `rad 76 = rad 1216 = 38`; the computationally
smallest one is `a = 1`, `d = 6`.) -/
theorem erdos_woods_two_conditions_fail :
    ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
      ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ)) := by
  sorry

end ABC
