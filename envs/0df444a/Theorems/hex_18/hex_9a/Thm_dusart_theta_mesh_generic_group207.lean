-- Prove2me | Theorems.hex_18.hex_9a.Thm_dusart_theta_mesh_generic_group207
-- name    : dusart_theta_mesh_generic_group207
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:35:50.900062+00:00
-- url     : https://prove2.me/theorems/189ace16-1c6f-4292-82f0-905d31615eff
-- title:
--   Verified numerical interval from 1861607680 to 1878384896
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(1861607680, 1878384896; 1861568408677568, 1878340209755926).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group207 : DusartNumeric.GenericSpec 1861607680 1878384896 1861568408677568 1878340209755926 := by sorry
