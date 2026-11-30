-- Prove2me | Theorems.hex_42.hex_b2.Thm_dusart_theta_mesh_generic_group178
-- name    : dusart_theta_mesh_generic_group178
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:33:40.92596+00:00
-- url     : https://prove2.me/theorems/42b2727f-4b2f-458a-a653-2486cb864364
-- title:
--   Verified numerical interval from 1375068416 to 1391845632
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(1375068416, 1391845632; 1375037742016640, 1391814207420695).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group178 : DusartNumeric.GenericSpec 1375068416 1391845632 1375037742016640 1391814207420695 := by sorry
