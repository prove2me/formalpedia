-- Prove2me | Theorems.hex_48.hex_88.Thm_dusart_theta_mesh_generic_group391
-- name    : dusart_theta_mesh_generic_group391
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:56:56.075954+00:00
-- url     : https://prove2.me/theorems/4888514e-bd6b-444c-8fcf-087ca95299e1
-- title:
--   Verified numerical interval from 4948615424 to 4965392640
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(4948615424, 4965392640; 4948544727062222, 4965331966797897).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group391 : DusartNumeric.GenericSpec 4948615424 4965392640 4948544727062222 4965331966797897 := by sorry
