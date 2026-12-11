-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.cd1_sign_classification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:27:31.579856+00:00
-- url     : https://prove2.me/submissions/31df0710-a793-44bd-8eda-6adfbe089644

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F
import Theorems.hex_c1.hex_d2.Thm_MetricGraphVertexZetaSharp_cdn_sign_classification_all_d_n

open MetricGraphVertexZetaSharp

theorem solution (d : Nat) (hd : d >= 1) :
    (d = 2 → 8 * (d - 1) = d * d * d) ∧
    (d ≠ 2 → 8 * (d - 1) < d * d * d) := by
  have h := cdn_sign_classification_all_d_n d 1 hd (by omega)
  refine ⟨?_, ?_⟩
  · intro h2
    have h0 := h.1 h2
    simp only [Nat.pow_one] at h0
    have hmul : d * (d * d) = d * d * d := (Nat.mul_assoc d d d).symm
    omega
  · intro hne
    have h0 := h.2 hne
    simp only [Nat.pow_one] at h0
    have hmul : d * (d * d) = d * d * d := (Nat.mul_assoc d d d).symm
    omega
