-- Prove2me | Theorems.hex_20.hex_bb.Thm_dusart_theta_mesh_generic_group502
-- name    : dusart_theta_mesh_generic_group502
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:10:29.664734+00:00
-- url     : https://prove2.me/theorems/20bbf569-cc4a-4af5-8166-0ca16578a355
-- title:
--   Verified numerical interval from 6810886400 to 6827663616
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(6810886400, 6827663616; 6810831926992327, 6827612744967930).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group502 : DusartNumeric.GenericSpec 6810886400 6827663616 6810831926992327 6827612744967930 := by sorry
