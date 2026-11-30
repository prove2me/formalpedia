-- Prove2me | Theorems.hex_22.hex_0f.Thm_dusart_theta_mesh_generic_group576
-- name    : dusart_theta_mesh_generic_group576
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:19:01.069978+00:00
-- url     : https://prove2.me/theorems/220fe76c-8d90-4505-ad0e-b8dc50abdd7b
-- title:
--   Verified numerical interval from 8052400384 to 8069177600
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(8052400384, 8069177600; 8052306946255057, 8069086353756685).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group576 : DusartNumeric.GenericSpec 8052400384 8069177600 8052306946255057 8069086353756685 := by sorry
