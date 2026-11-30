-- Prove2me | Theorems.hex_43.hex_76.Thm_dusart_theta_mesh_generic_group468
-- name    : dusart_theta_mesh_generic_group468
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:07:11.672184+00:00
-- url     : https://prove2.me/theorems/4376a018-c2ce-43f4-a2c0-ddc15cc10874
-- title:
--   Verified numerical interval from 6240461056 to 6257238272
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(6240461056, 6257238272; 6240415750874133, 6257181700861228).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group468 : DusartNumeric.GenericSpec 6240461056 6257238272 6240415750874133 6257181700861228 := by sorry
