-- Prove2me | solution 3 for GJKKL.isGreedySeq_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:20.355466+00:00
-- url     : https://prove2.me/submissions/6a164764-36de-49bc-9a2d-e8ce8bc3026e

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsGreedySeq; try unfold avail; first | tauto | simp_all | grind | aesop)
