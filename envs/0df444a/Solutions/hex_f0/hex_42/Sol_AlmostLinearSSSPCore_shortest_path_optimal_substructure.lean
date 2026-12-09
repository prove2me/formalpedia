-- Prove2me | solution 1 for AlmostLinearSSSPCore.shortest_path_optimal_substructure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:45:14.727047+00:00
-- url     : https://prove2.me/submissions/49c9c3cc-3414-4fd5-8e55-c14271a2fdb6

import Definitions.hex_0b.hex_0d.Def_AlmostLinearSSSPCore_8M7SSF

open AlmostLinearSSSPCore

theorem solution {V : Type} (W : V → V → Int → Prop)
    (s u t : V) (c1 c2 : Int)
    (hp1 : WWalk W s u c1) (hp2 : WWalk W u t c2)
    (hmin : ∀ c, WWalk W s t c → c1 + c2 ≤ c) :
    (∀ c1', WWalk W s u c1' → c1 ≤ c1') ∧
    (∀ c2', WWalk W u t c2' → c2 ≤ c2') := by
  have hcat : ∀ a b c x y, WWalk W a b x → WWalk W b c y → WWalk W a c (x + y) := by
    intro a b c x y hw1 hw2
    induction hw1 with
    | nil _ => rw [Int.zero_add]; exact hw2
    | cons he _ ih => rw [Int.add_assoc]; exact WWalk.cons he (ih hw2)
  constructor
  · intro c1' hp1'
    have htot := hmin (c1' + c2) (hcat s u t c1' c2 hp1' hp2)
    omega
  · intro c2' hp2'
    have htot := hmin (c1 + c2') (hcat s u t c1 c2' hp1 hp2')
    omega
