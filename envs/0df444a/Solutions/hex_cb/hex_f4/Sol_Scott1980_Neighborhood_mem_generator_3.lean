-- Prove2me | solution 3 for Scott1980.Neighborhood.mem_generator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:51:50.924011+00:00
-- url     : https://prove2.me/submissions/42e5d451-63b4-4b9e-91d2-4506620600aa

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
theorem solution {i n : ℕ} : n ∈ generator i ↔ n.testBit i = true := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold generator; try unfold n.testBit; try unfold true; first | tauto | simp_all | grind | aesop)
