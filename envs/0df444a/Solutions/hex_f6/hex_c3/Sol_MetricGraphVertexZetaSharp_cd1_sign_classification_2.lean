-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.cd1_sign_classification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:27:40.509482+00:00
-- url     : https://prove2.me/submissions/7eb81ef0-4c23-400b-abbd-d528dc552968

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d : Nat) (hd : d >= 1) :
    (d = 2 → 8 * (d - 1) = d * d * d) ∧
    (d ≠ 2 → 8 * (d - 1) < d * d * d) := by
  constructor
  · intro h; subst h; norm_num
  · intro h
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : e ≠ 1 := by omega
    have h2 : e = 0 ∨ e ≥ 2 := by omega
    rcases h2 with rfl | h2
    · norm_num
    · nlinarith [sq_nonneg (e - 2 : Int), Nat.mul_le_mul h2 h2, Nat.zero_le e]
