-- Prove2me | solution 1 for ProportionalBipartite.eta_le_k_mul_propUpper
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:43:05.319458+00:00
-- url     : https://prove2.me/submissions/3353e5b3-5c22-4cb3-ad29-a35ab3e2c61f

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution {eta k : Nat} (hk : 1 ≤ k) :
    eta ≤ k * propUpper eta k := by
  unfold propUpper
  have hmod : (eta + k - 1) % k < k := Nat.mod_lt _ hk
  have hdiv := Nat.div_add_mod (eta + k - 1) k
  omega
