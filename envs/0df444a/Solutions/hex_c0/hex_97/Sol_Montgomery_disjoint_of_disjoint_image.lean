-- Prove2me | solution 1 for Montgomery.disjoint_of_disjoint_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:10:02.824435+00:00
-- url     : https://prove2.me/submissions/98a2d398-3406-4e3c-8993-53bba74ba5c2

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {s t : Finset V}
    (h : Disjoint (s.image part) (t.image part)) : Disjoint s t := by
  rw [disjoint_left] at h ⊢
  intro x hxs hxt
  exact h (mem_image_of_mem part hxs) (mem_image_of_mem part hxt)
end Montgomery
