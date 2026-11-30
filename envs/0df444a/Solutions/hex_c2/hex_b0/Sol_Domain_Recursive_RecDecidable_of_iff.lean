-- Prove2me | solution 1 for Domain.Recursive.RecDecidable.of_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:55.080913+00:00
-- url     : https://prove2.me/submissions/2cd38fc1-b097-4583-a3b0-89e097591334

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans


set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
namespace RecDecidable
theorem _root_.solution {p q : ℕ → Prop} (h : ∀ n, q n ↔ p n) (hp : RecDecidable p) :
    RecDecidable q := by
  obtain ⟨f, hf, hfe⟩ := hp
  exact ⟨f, hf, fun n => (h n).trans (hfe n)⟩
end RecDecidable
end Domain.Recursive
