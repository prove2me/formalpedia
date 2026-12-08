-- Prove2me | solution 3 for SemigroupBetti.GenData.nabla_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:25.198892+00:00
-- url     : https://prove2.me/submissions/a47df5c1-2854-4024-859d-cf248d30d09e

module
public import Definitions.hex_3d.hex_80.Def_SemigroupBetti_Defs
public import Definitions.hex_c1.hex_e5.Def_SemigroupBetti_Fiber
set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open Finset
open SemigroupBetti.GenData
variable (G : GenData)
theorem solution {d : ℕ} {z z' : G.fiber d} :
    (G.nabla d).Adj z z' ↔ z ≠ z' ∧ SharesVar z.1 z'.1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold G.nabla; try unfold Adj; try unfold SharesVar; first | tauto | simp_all | grind | aesop)
