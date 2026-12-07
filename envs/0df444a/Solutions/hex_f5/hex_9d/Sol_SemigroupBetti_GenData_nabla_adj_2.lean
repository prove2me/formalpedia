-- Prove2me | solution 2 for SemigroupBetti.GenData.nabla_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:41.352615+00:00
-- url     : https://prove2.me/submissions/ebaa668d-125b-4f52-924a-d952a8395d25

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
