-- Prove2me | solution 1 for GroupIsoDepth.LowerBounds.observation_5_1_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T15:09:22.449324+00:00
-- url     : https://prove2.me/submissions/6a1cce88-f53f-4a1d-974f-3a20eee2a724

import Mathlib
import Definitions.hex_5b.hex_b3.Def_GroupIsoDepth_LowerBounds_CayleyTables

/-!
Informal proof. `fst (diagPair x)` and `snd (diagPair x)` both unfold to `x`, so
`GpI n (diagPair x)` says: `entry x` is a group table (twice) and `TableIso (entry x) (entry x)`.
The forward direction keeps the first conjunct. For the converse, the identity permutation
witnesses `TableIso T T`: `T a b = c ↔ T a b = c`.
-/

open GroupIsoDepth.LowerBounds

theorem solution (n : ℕ) (x : TableVar n → Bool) :
    GpI n (diagPair x) ↔ ValidGroup n x := by
  constructor
  · rintro ⟨h, -, -⟩
    exact h
  · intro h
    exact ⟨h, h, 1, fun _ _ _ => Iff.rfl⟩
