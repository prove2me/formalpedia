-- Prove2me | Theorems.hex_21.hex_51.Thm_DynStrings_Supplement_padding_first_failure_mass
-- name    : DynStrings.Supplement.padding_first_failure_mass
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-07T19:21:17.544152+00:00
-- url     : https://prove2.me/theorems/21513e48-b6a3-589d-b63d-64b845954e7c
-- title:
--   First-failure identity for exact lazy padding
-- statement:
--   Let N and D be natural numbers with N at most D and D positive, and let R and J be positive natural numbers. Write p = N/D. For u padding slots, sum over j from 0 through u−1 the product of the uniform candidate weight 1/J, the amplified loss weight R J (D−N)/D, and the survival weight p^j. Multiplying this sum by the gate weight 1/R gives exactly 1−p^u. All ratios and subtraction in the outer identity are taken in the extended nonnegative reals.
-- source:
--   Supporting probability identity for the exact Word-RAM cost obligation in Optimal Dynamic Strings in Compressed Space by Duyster, Kociumaka, and Komlós, Section 6. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Mathlib

open scoped ENNReal

theorem DynStrings.Supplement.padding_first_failure_mass (R J D N u : ℕ) (rPos : 0 < R) (jPos : 0 < J)
    (dPos : 0 < D) (nFit : N ≤ D) :
    (1 / (R : ENNReal)) *
      (∑ j ∈ Finset.range u, (1 / (J : ENNReal)) *
        ((↑(R * J * (D - N)) : ENNReal) / D) * ((N : ENNReal) / D) ^ j) =
      1 - ((N : ENNReal) / D) ^ u := by sorry
