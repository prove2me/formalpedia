-- Prove2me | Theorems.hex_0c.hex_be.Thm_NConjecture_n_conjecture_four_implies_abc
-- name    : NConjecture.n_conjecture_four_implies_abc
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-14T16:44:46.865819+00:00
-- url     : https://prove2.me/theorems/0cbe3755-fd9b-5f92-97ab-ca38a09e6445
-- title:
--   The $n=4$ case of the Browkin–Brzeziński $n$-conjecture implies abc
-- statement:
--   Let `n = 4` in the Browkin-Brzezinski `n`-conjecture: for every `eps > 0` there is `C > 0` such that every admissible quadruple `a_1 + a_2 + a_3 + a_4 = 0` (gcd one, no vanishing proper subsum) satisfies `max |a_i| <= C * rad(a_1 a_2 a_3 a_4)^(3 + eps)`, the exponent being `2n - 5 = 3`. Then the abc conjecture holds: for every `eps > 0` there is `K > 0` such that all positive pairwise coprime `a, b, c` with `a + b = c` satisfy `c < K * rad(abc)^(1 + eps)`. The reduction is the cube tuple `(a^3, b^3, 3abc, -c^3)`: it sums to zero by `a^3 + b^3 + 3abc = c^3`, has gcd one and no vanishing proper subsum (three entries are positive and the fourth negative, so a proper subsum avoiding `-c^3` is positive and one containing it is the negative of a nonempty sum of positive entries); its largest entry is `c^3` and its radical is that of `3abc`, hence at most `3 rad(abc)`. Applying the `n = 4` case with exponent `3 + 3eps` gives `c^3 <= C * (3 rad(abc))^(3+3eps)`, i.e. `c < K * rad(abc)^(1+eps)` after taking cube roots. This is the `n = 4` instance of Browkin-Brzezinski's theorem that the `n`-conjecture for any `n >= 4` implies abc, proved here without their polynomial identity: the degree-3 homogenization above is enough.
-- source:
--   J. Browkin, J. Brzeziński, Some remarks on the abc-conjecture, Math. Comp. 62(206) (1994), 931-939 (the n-conjecture for n >= 4 implies abc; here the n = 4 case via the degree-3 homogenization (a^3, b^3, 3abc, -c^3)).

import Mathlib
import Definitions.hex_2b.hex_1f.Def_NConjecture_Defs

open scoped BigOperators

namespace NConjecture

/-- **The `n = 4` case of the Browkin–Brzeziński `n`-conjecture implies abc.**

For `a + b = c` the identity `a ^ 3 + b ^ 3 + 3 a b c = c ^ 3` turns every abc triple into
the admissible `4`-tuple `(a ^ 3, b ^ 3, 3 a b c, -c ^ 3)`, whose radical is that of `3 a b c`.
Since `2 * 4 - 5 = 3`, the `n = 4` instance of the `n`-conjecture bounds `c ^ 3` by
`rad(abc) ^ (3 + ε)`, which is precisely abc with exponent `1 + ε/3`.

This is the `n = 4` instance of Browkin–Brzeziński's theorem that the `n`-conjecture for any
`n ≥ 4` implies abc; unlike their general argument it needs no polynomial identity, only the
degree-`3` homogenization above.  The converse fails (see `abc_false_implies_n_false` only for
the contrapositive direction, and the quality computations of Browkin–Brzeziński Theorem 1):
abc does *not* imply the `n = 4` case. -/
theorem n_conjecture_four_implies_abc (h : conjAt 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        Nat.Coprime a b → Nat.Coprime b c → Nat.Coprime a c →
        a + b = c →
        (c : ℝ) < K * (∏ p ∈ (a * b * c).primeFactors, (p : ℝ)) ^ (1 + ε) := by
  sorry

end NConjecture
