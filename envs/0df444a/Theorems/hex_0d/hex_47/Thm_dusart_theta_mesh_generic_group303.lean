-- Prove2me | Theorems.hex_0d.hex_47.Thm_dusart_theta_mesh_generic_group303
-- name    : dusart_theta_mesh_generic_group303
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:46:54.480909+00:00
-- url     : https://prove2.me/theorems/0d47d237-a732-4f48-a745-47db668db9cb
-- title:
--   Verified numerical interval from 3472220416 to 3488997632
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(3472220416, 3488997632; 3472150344590869, 3488937357952496).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group303 : DusartNumeric.GenericSpec 3472220416 3488997632 3472150344590869 3488937357952496 := by sorry
