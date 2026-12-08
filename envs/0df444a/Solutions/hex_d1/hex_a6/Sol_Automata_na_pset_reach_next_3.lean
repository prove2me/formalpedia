-- Prove2me | solution 3 for Automata.na_pset_reach_next
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:20.237782+00:00
-- url     : https://prove2.me/submissions/8f6c4cb8-3409-4e51-8bd3-6175089e26b2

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold M.PSet.DetRun; try unfold M.next; first | rfl | omega | ring | norm_num | simp_all | grind)
