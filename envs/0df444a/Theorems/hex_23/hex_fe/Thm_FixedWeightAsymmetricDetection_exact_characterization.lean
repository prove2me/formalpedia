-- Prove2me | Theorems.hex_23.hex_fe.Thm_FixedWeightAsymmetricDetection_exact_characterization
-- name    : FixedWeightAsymmetricDetection.exact_characterization
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:45:33.522257+00:00
-- url     : https://prove2.me/theorems/23fee04b-5a8c-5abd-81ee-6a31fa707c0f
-- title:
--   Exact asymmetric error tradeoff for adaptive fixed-weight black-box detection
-- statement:
--   For N unstructured Boolean coordinates promised either all zero or exactly r ones, with 1 ≤ r ≤ N, an adaptive randomized algorithm that makes at most q distinct-coordinate queries exists with false-positive probability at most α on the all-zero input and false-negative probability at most β on every r-element marked set if and only if (1−α)·binom(N−q,r)/binom(N,r) ≤ β; interpret binom(N−q,r) as zero when q>N−r. The bounds assume 0≤α<1 and 0≤β≤1. Both directions cover arbitrary randomized strategies, including adaptive policies mixed with arbitrary real probability weights; they are not restricted to uniformly sampled finite random bits.
-- source:
--   Research candidate fixed-weight-asymmetric-blackbox-detection, events P02:144 and P02:145, source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Definitions.hex_a4.hex_db.Def_T69P02FixedWeight

theorem FixedWeightAsymmetricDetection.exact_characterization : FixedWeightAsymmetricDetection.ExactCharacterization := by sorry
