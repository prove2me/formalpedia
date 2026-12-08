-- Prove2me | solution 2 for GJKKL.isGreedySeq_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:53:03.520658+00:00
-- url     : https://prove2.me/submissions/4989f748-7847-4d85-a970-9942210f6aa0

module
public import Definitions.hex_06.hex_c1.Def_GJKKL_History_Basic
public import Definitions.hex_8f.hex_ec.Def_GJKKL_Statement
public import Definitions.hex_c0.hex_11.Def_GJKKL_Greedy_Process
set_option autoImplicit true
@[expose] public section
public section
open GJKKL
open Finset Pseudorandom History
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution {H : Finset (Finset V)} {a : Finset V} {h : List (Finset V)} :
    IsGreedySeq H (a :: h) ↔ IsGreedySeq H h ∧ a ∈ avail H h := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
