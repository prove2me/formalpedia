-- Prove2me | Theorems.hex_09.hex_fd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08213
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c08213
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-13T12:35:38.468525+00:00
-- url     : https://prove2.me/theorems/09fdfb03-8dc8-43b9-83e6-13e918b5edd3
-- title:
--   Short prime intervals, ladder chunk 8213 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   25915520028114836803 < n \le 25978877028859933261,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 8213 of 8766 (group 165 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c08213 (n : Nat)
    (hn : 25915520028114836803 < n) (hupper : n <= 25978877028859933261) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
