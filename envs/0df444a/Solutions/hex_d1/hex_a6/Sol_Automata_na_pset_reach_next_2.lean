-- Prove2me | solution 2 for Automata.na_pset_reach_next
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:47.489414+00:00
-- url     : https://prove2.me/submissions/872d9b20-d61d-4ea2-8996-7eac2a3e3024

import Definitions.hex_d1.hex_a3.Def_AutomataTheory_Automata_Det
import Definitions.hex_9d.hex_3b.Def_AutomataTheory_Automata_PSet
set_option autoImplicit true
open Function Set Filter Stream'
attribute [local instance_reducible] Stream'
open Automata
variable {A : Type}
attribute [local instance_reducible] NA.PSet
variable {M : NA A}
theorem solution (as : Stream' A) (k : ℕ) :
    M.PSet.DetRun as (k + 1) = ⋃ s ∈ M.PSet.DetRun as k, M.next s (as k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
