-- Prove2me | Theorems.hex_31.hex_6d.Thm_Sublemma_OEIS_oeis_a293379
-- name    : Sublemma.OEIS.oeis_a293379
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:18.452572+00:00
-- url     : https://prove2.me/theorems/316dfaa2-480a-58e8-97fd-cb12b3fe6760
-- title:
--   OEIS A293379: G.f. exp( Sum_{n>=1} A052886(n) x^n / n )
-- statement:
--   # OEIS A293379: G.f. exp( Sum_{n>=1} A052886(n) x^n / n )
--
--   Source: https://oeis.org/A293379
--   Credit: Sudharsan Rajendiran
--
--   A293379 (offset 0) has o.g.f. `exp( Sum_{n>=1} A052886(n) x^n / n )`, where A052886 has e.g.f.
--   `(1 - sqrt(5 - 4 exp(x)))/2`, the series reversion of `log(1 + x - x^2)`. Paul D. Hanna (Oct 2017)
--   motivates the sequence by a conjecture (C1): for an integer series `G` with `G(0) = G'(0) = 1`, if
--   `Sum_{n>=1} L(n) x^n/n!` is the series reversion of `log(G(x))`, then `exp( Sum_{n>=1} L(n) x^n/n )`
--   is an integer series. We state the case of this sequence (`G = 1 + x - x^2`): every term of
--   A293379 is an integer.
--
--   Conventions (over `ℚ`):
--   * The e.g.f. `F` of A052886 is characterized by `F(0) = 0` and `F - F^2 = exp(x) - 1`
--     (equivalently `1 + F - F^2 = exp(x)`, i.e. `F` is the reversion of `log(1 + x - x^2)`); this
--     determines `F` uniquely, and `A052886(n) = n! [x^n] F`.
--   * The series `A = exp( Sum_{n>=1} L(n) x^n / n )` is described without the exponential by
--     `A(0) = 1` and the logarithmic-derivative identity `x A' = A * Sum_{n>=1} L(n) x^n`, which
--     determines `A` uniquely.
-- source:
--   https://oeis.org/A293379

import Mathlib
import Definitions.hex_ce.hex_80.Def_Sublemma_Rem_oeis_a293379

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a293379 : ∀ F A : PowerSeries ℚ, IsEgfA052886 F → IsGf F A →
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n A = z := by sorry
end Sublemma.OEIS
