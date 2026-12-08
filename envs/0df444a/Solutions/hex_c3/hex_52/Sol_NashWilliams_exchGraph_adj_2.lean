-- Prove2me | solution 2 for NashWilliams.exchGraph_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:54:17.361052+00:00
-- url     : https://prove2.me/submissions/d03d3138-42c5-4961-b570-6d3f5d8cd50d

module
public import Mathlib
public import Definitions.hex_08.hex_e4.Def_TreePackingLib_NashWilliamsAux
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph Function
open NashWilliams
variable {V : Type*}
variable {G : SimpleGraph V} {k : ℕ}
theorem solution {F₀ : Fin k → SimpleGraph V} {a b : V} :
    (exchGraph G F₀).Adj a b ↔ ∃ F, Relation.ReflTransGen (Step G) F₀ F ∧ Uncov G F a b := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
