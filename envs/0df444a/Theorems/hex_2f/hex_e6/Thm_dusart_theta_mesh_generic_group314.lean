-- Prove2me | Theorems.hex_2f.hex_e6.Thm_dusart_theta_mesh_generic_group314
-- name    : dusart_theta_mesh_generic_group314
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:48:55.51096+00:00
-- url     : https://prove2.me/theorems/2fe6d806-86e6-4fbb-9fbc-920fbf5c6047
-- title:
--   Verified numerical interval from 3656769792 to 3673547008
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(3656769792, 3673547008; 3656730622796163, 3673509455822833).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group314 : DusartNumeric.GenericSpec 3656769792 3673547008 3656730622796163 3673509455822833 := by sorry
