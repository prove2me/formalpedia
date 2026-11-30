-- Prove2me | Theorems.hex_1b.hex_52.Thm_dusart_theta_mesh_generic_group646
-- name    : dusart_theta_mesh_generic_group646
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:28:51.019158+00:00
-- url     : https://prove2.me/theorems/1b525990-c6ea-4f41-b5c7-d08663781891
-- title:
--   Verified numerical interval from 9226805504 to 9243582720
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(9226805504, 9243582720; 9226690814079669, 9243480414236856).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group646 : DusartNumeric.GenericSpec 9226805504 9243582720 9226690814079669 9243480414236856 := by sorry
