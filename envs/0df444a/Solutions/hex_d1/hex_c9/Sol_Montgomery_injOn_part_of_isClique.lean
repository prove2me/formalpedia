-- Prove2me | solution 1 for Montgomery.injOn_part_of_isClique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:24:36.810772+00:00
-- url     : https://prove2.me/submissions/6ea21b17-0b06-41f7-95b2-1842d138665b

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {K : Finset V}
    (hK : G.IsClique (K : Set V)) : Set.InjOn part K := by
  intro x hx y hy hxy
  by_contra hne
  exact hG x y (hK hx hy hne) hxy
end Montgomery
