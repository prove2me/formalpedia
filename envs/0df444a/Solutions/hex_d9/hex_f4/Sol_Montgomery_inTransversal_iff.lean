-- Prove2me | solution 1 for Montgomery.inTransversal_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:28:20.247001+00:00
-- url     : https://prove2.me/submissions/423d6f38-1886-49c7-b236-a538ed7c46a2

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {j : Fin r} {w : Fin r → V} {u : V} :
    InTransversal j w u ↔ u ∈ (univ.erase j).image w := by
  simp only [InTransversal, mem_image, mem_erase, mem_univ, and_true]
end Montgomery
