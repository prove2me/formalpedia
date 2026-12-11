-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.bound_state_l2_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:23:28.175228+00:00
-- url     : https://prove2.me/submissions/074b5271-81ce-4e14-b99b-9f7f32805762

import Mathlib
import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp
theorem solution (d : Nat) (hd : d >= 3) :
    (d - 1) * (d - 1) - 1 = d * (d - 2) ∧
    (d * (d - 2) + d) = d * (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have h1 : k + 3 - 1 = k + 2 := by omega
  have h2 : k + 3 - 2 = k + 1 := by omega
  rw [h1, h2]
  constructor
  · have : (k+2)*(k+2) = (k+3)*(k+1) + 1 := by ring
    omega
  · ring
