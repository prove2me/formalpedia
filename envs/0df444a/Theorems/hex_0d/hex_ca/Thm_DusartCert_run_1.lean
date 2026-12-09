-- Prove2me | Theorems.hex_0d.hex_ca.Thm_DusartCert_run_1
-- name    : DusartCert.run_1
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-10-16T20:36:12.225037+00:00
-- url     : https://prove2.me/theorems/0dcaa0b6-3af8-4497-b4d4-3b7cc475213c
-- title:
--   Dusart finite-range certificate, block 1
-- statement:
--   The kernel checker `DusartCert.run` with $Q=2^{64}$ accepts certificate block 1 (definition `DusartCert.Gen.items1`) and maps the state
--
--   $$(157007, 30, 28914026580724975665, 295187783405350399, 157007)\ \longmapsto\ (313909, 38, 29949838536048777621, 295190170988520029, 313909),$$
--
--   where a state is (current wheel candidate $n$, wheel index, $Q$-scaled upper sum of $1/p$ over primes $11\le p<n$, $Q$-scaled upper sum of $-\log(1-1/p)-1/p$ over the same primes, left end of the next mesh cell). Every mesh cell closed inside the block passed its check.
--
--   This is one of 24 blocks of the kernel-checked finite range of Dusart's Theorem 6.10; the blocks chain, from the initial state $(11,1,0,0,10372)$ to $n=3594643$.
-- source:
--   P. Dusart, Estimates of some functions over primes without R.H., arXiv:1002.0442 (2010), Theorem 6.10 (upper bound for x ≥ 10372) and Theorem 5.2 (k = 2, η = 0.2, x ≥ 3 594 641); the proof of Theorem 6.10 closes the range below 3 594 641 by a computer check.

import Definitions.hex_1f.hex_67.Def_DusartCertData_1

theorem DusartCert.run_1 :
    DusartCert.run (2 ^ 64) 4823768287920834435 DusartCert.Gen.items1 (157007, 30, 28914026580724975665, 295187783405350399, 157007) =
    some (313909, 38, 29949838536048777621, 295190170988520029, 313909) := by sorry
