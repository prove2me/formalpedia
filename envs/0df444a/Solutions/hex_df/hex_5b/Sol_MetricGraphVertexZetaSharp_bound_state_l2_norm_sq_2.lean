-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.bound_state_l2_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:23:55.757355+00:00
-- url     : https://prove2.me/submissions/0e694e82-5ecb-423a-a748-9bf0c1b59b39

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d : Nat) (hd : d >= 3) :
    (d - 1) * (d - 1) - 1 = d * (d - 2) ∧
    (d * (d - 2) + d) = d * (d - 1) := by
  have h1 : d = (d - 2) + 2 := by omega
  have h2 : d - 1 = (d - 2) + 1 := by omega
  refine ⟨?_, ?_⟩
  · generalize d - 2 = u at h1 h2 ⊢
    rw [h2, h1]
    have lhs : (u + 1) * (u + 1) = u * u + 2 * u + 1 := by
      calc (u + 1) * (u + 1) = (u + 1) * u + (u + 1) * 1 := Nat.mul_add _ _ _
      _ = u * u + 1 * u + (u + 1) := by rw [Nat.add_mul, Nat.mul_one]
      _ = u * u + 2 * u + 1 := by omega
    have rhs : (u + 2) * u = u * u + 2 * u := Nat.add_mul u 2 u
    omega
  · have hm : d * (d - 2) + d = d * ((d - 2) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hm, ← h2]
