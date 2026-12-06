-- Prove2me | Theorems.hex_31.hex_56.Thm_RamanujanLostNotebook_PartI_entry_5_4_4
-- name    : RamanujanLostNotebook.PartI.entry_5_4_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:02:38.868975+00:00
-- url     : https://prove2.me/theorems/3156be26-2f5c-4a7f-937d-85efd6e38faf
-- title:
--   Singular modulus 31 gives a finite-fraction zero
-- statement:
--   Differs from the printed source: The value t=31’s positive singular-modulus expression is supplied by the book’s authors, not by Ramanujan; p.140 explicitly notes the missing manuscript parameter. We retain that editorial completion, with ordinary nonzero divisors in the conclusion.
--   Here k′=sqrt(1−k²), ℓ′=sqrt(1−ℓ²), and K(k)=integral from 0 to π/2 of 1/sqrt(1−k²sin²x). For every real 0<k<1 with K(sqrt(1−k²))/K(k)=sqrt(31), put t=2^(1/3)(k sqrt(1−k²))^(1/12), using positive real powers. Then the finite nested fraction 1 - t / (1 - t ^ 3) is zero and all its divisors are nonzero.
--
--   **Discrepancy from the printed source.** The value t=31’s positive singular-modulus expression is supplied by the book’s authors, not by Ramanujan; p.140 explicitly notes the missing manuscript parameter. We retain that editorial completion, with ordinary nonzero divisors in the conclusion.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.4.4, p. 140, eq. (5.4.18).

import Mathlib
import Definitions.hex_be.hex_25.Def_RamanujanLostNotebook_PartI_ch05_ch05K
import Definitions.hex_be.hex_3a.Def_RamanujanLostNotebook_PartI_ch05_ch05T
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem entry_5_4_4 (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1)
    (hK : ch05K (Real.sqrt (1 - k ^ 2)) / ch05K k = Real.sqrt 31) :
    let t := ch05T k
    1 - t ^ 3 ≠ 0 ∧
      1 - t / (1 - t ^ 3) = 0 := by sorry
end RamanujanLostNotebook.PartI
