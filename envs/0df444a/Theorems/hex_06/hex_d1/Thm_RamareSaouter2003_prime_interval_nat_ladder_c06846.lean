-- Prove2me | Theorems.hex_06.hex_d1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06846
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c06846
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-13T01:12:00.736334+00:00
-- url     : https://prove2.me/theorems/06d1fd1d-1aee-49c5-8301-04cf23daf887
-- title:
--   Short prime intervals, ladder chunk 6846 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   573230776014145313 < n \le 574853752936401559,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 6846 of 8766 (group 137 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c06846 (n : Nat)
    (hn : 573230776014145313 < n) (hupper : n <= 574853752936401559) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
