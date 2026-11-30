-- Prove2me | Theorems.hex_42.hex_9c.Thm_GRH_coprime_moebius_reciprocal_log_bound_uniform_in_the_modulus
-- name    : GRH.coprime_moebius_reciprocal_log_bound_uniform_in_the_modulus
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T07:17:44.477532+00:00
-- url     : https://prove2.me/theorems/429c6e57-11aa-573c-9d39-74afde568fb0
-- title:
--   A square-root modulus bound for the logarithmically weighted coprime Möbius reciprocal sum
-- statement:
--   There is an absolute K such that the sum of μ(n)/n over n ≤ U with gcd(n,q)=1 has absolute value at most K sqrt(q)/L(U), for every positive q and every cutoff U.
-- source:
--   All-moduli estimates for the centered Möbius sum in https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and the rational-frequency input in https://prove2.me/theorems/3c4c709a-0ebf-5c49-8c21-108fcef7e8b6 . Write L(N)=1+log(N+1). Modulus-one input and finite prime-removal identity https://prove2.me/submissions/b73a3363-e64e-4682-b876-64d7495c96e8 .

import Definitions.hex_5e.hex_71.Def_GRH_LogarithmicMoebius

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum

theorem GRH.coprime_moebius_reciprocal_log_bound_uniform_in_the_modulus : ∃ K : ℝ, 0≤K ∧ ∀ (q : ℕ) [NeZero q] (U : ℕ),
    |GRH.reducedMoebiusHarmonic q U| * scale U ≤ K*Real.sqrt q := by sorry
