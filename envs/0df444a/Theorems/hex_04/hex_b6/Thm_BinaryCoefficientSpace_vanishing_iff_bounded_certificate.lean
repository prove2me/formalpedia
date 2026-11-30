-- Prove2me | Theorems.hex_04.hex_b6.Thm_BinaryCoefficientSpace_vanishing_iff_bounded_certificate
-- name    : BinaryCoefficientSpace.vanishing_iff_bounded_certificate
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:24:06.422565+00:00
-- url     : https://prove2.me/theorems/04b62a1b-510c-5279-ad28-55fa5709a9d8
-- title:
--   Width-bounded inclusion certificates for vanishing of a binary sum of separated products
-- statement:
--   Let a polynomial over the binary field be supplied as a sum of $k$ separated products. Write $x$ for the $k$ initial coefficients and list the diagonal coefficient vectors of each successive univariate factor. The polynomial vanishes coefficientwise if and only if there exist binary column frames, each with $k$ slots (zero padding allowed), such that the initial vector lies in the first span, each diagonal transition sends every displayed column into the next span, and final-column parities are zero. Equality with the reachable prefix space is not required. This characterizes vanishing for the given separated representation; it does not extract such a representation from a general circuit.
-- source:
--   Formalized research result, inventory entry P06-16.

import Definitions.hex_1a.hex_c7.Def_B66P0616
open BinaryCoefficientSpace

theorem BinaryCoefficientSpace.vanishing_iff_bounded_certificate (k : Nat) (ds : List (List (BinaryCoefficientSpace.V k))) (x : BinaryCoefficientSpace.V k) : BinaryCoefficientSpace.vanish k ds x ↔ BinaryCoefficientSpace.certified k ds x := by sorry
