-- Prove2me | Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
-- name    : Helfgott.ramare_moebius_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T12:36:35.561184+00:00
-- url     : https://prove2.me/theorems/391554ed-92b6-5e93-9186-ba2e66b72bd8
-- title:
--   [H,(2.21)] Ramare's bound |sum_{n<=x} mu(n)/n| <= 0.03/log x for x >= 11815
-- statement:
--   ## Ramare's explicit Mobius bound, [H, (2.21)]
--
--   For every real $x\ge 11815$,
--   $$\Bigl|\sum_{n\le x}\frac{\mu(n)}{n}\Bigr|\le \frac{0.03}{\log x}.$$
--
--   This is O. Ramare, *From explicit estimates for primes to explicit estimates for the Mobius function*, Acta Arith. 157 (2013), 365-379, Cor. 1.4, quoted in Helfgott's book as (2.21). It is a published unconditional theorem; in the repository it is derived from Platt's GRH verification via the `RSBounds` package, which is not available on this platform, so it enters here as a decomposition node.

import Mathlib

open Finset
open scoped ArithmeticFunction.Moebius

namespace Helfgott

theorem ramare_moebius_book (x : ℝ) (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by sorry

end Helfgott
