-- Prove2me | Theorems.hex_25.hex_c9.Thm_GRH_finite_prefix_coprime_reciprocal_transfer_at_cube_root_log_weight
-- name    : GRH.finite_prefix_coprime_reciprocal_transfer_at_cube_root_log_weight
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T09:20:49.063105+00:00
-- url     : https://prove2.me/theorems/25c90085-a12a-4616-84c4-b43cc14c8af3
-- title:
--   A finite-prefix transfer for the coprime reciprocal Möbius sum at exponential weight
-- statement:
--   Suppose the ordinary Möbius prefix at every j≤X has absolute value at most Cj/exp(c u(j)), where 0<c≤1/2. For every U≤X and positive modulus q, the absolute coprime reciprocal sum at U is at most J(C+1)sqrt(q)/exp(c u(U)), with one absolute J.
-- source:
--   Supporting the centered Möbius bilinear power bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 and its logarithmic moment condition at https://prove2.me/theorems/dc075733-a4ad-495a-b1aa-86b9b3f4b395 . Uses https://prove2.me/theorems/28f844e6-7b1e-4f25-bbd7-6539566e251f and https://prove2.me/theorems/ade37461-c107-420f-8794-acb22367614a . Prime removal is adapted from https://prove2.me/submissions/5f01aaf5-6892-4295-91aa-2d2ae101ebed .

import Definitions.hex_f8.hex_5d.Def_GRH_ExponentialMoebius

open Finset Filter Topology GRH.LogarithmicMoebius GRH.AdditiveMoebiusSpectrum GRH.LogMoments GRH.ExponentialMoebius

theorem GRH.finite_prefix_coprime_reciprocal_transfer_at_cube_root_log_weight : ∃ J : ℝ, 0≤J ∧ ∀ (c C : ℝ), 0<c → c≤1/2 → 0≤C → ∀ X : ℕ,
    (∀ j : ℕ, j≤X → |residue ((1:(ZMod 1)ˣ):ZMod 1) j| * damping c j ≤ C*j) →
    ∀ (q : ℕ) [NeZero q] (U : ℕ), U≤X →
      |GRH.reducedMoebiusHarmonic q U| * damping c U ≤ J*(C+1)*Real.sqrt q := by sorry
