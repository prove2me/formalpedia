-- Prove2me | solution 1 for AlmostLinearSSSPCore.nonneg_walk_and_concat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:44:57.695586+00:00
-- url     : https://prove2.me/submissions/e53f057a-467c-4cc8-8cf2-fce7facc4b6c

import Definitions.hex_0b.hex_0d.Def_AlmostLinearSSSPCore_8M7SSF

open AlmostLinearSSSPCore

theorem solution {V : Type} (W : V → V → Int → Prop)
    (hnn : ∀ u v w, W u v w → 0 ≤ w) :
    (∀ u t cost, WWalk W u t cost → 0 ≤ cost) ∧
    (∀ u v t c1 c2, WWalk W u v c1 → WWalk W v t c2 → WWalk W u t (c1 + c2)) := by
  constructor
  · intro u t cost hw
    induction hw with
    | nil _ => omega
    | cons he _ ih =>
      have hw0 := hnn _ _ _ he
      omega
  · intro u v t c1 c2 hw1 hw2
    induction hw1 with
    | nil _ =>
      have : (0 : Int) + c2 = c2 := Int.zero_add c2
      rw [this]; exact hw2
    | cons he _ ih =>
      rw [Int.add_assoc]
      exact WWalk.cons he (ih hw2)
