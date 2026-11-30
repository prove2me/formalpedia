-- Prove2me | solution 1 for Montgomery.nbrIn_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:38:44.223+00:00
-- url     : https://prove2.me/submissions/5525fff1-a92c-44a6-8e38-d37065b3f5ff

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
theorem _root_.solution (v : V) (i : Fin r) : nbrIn G part v i ⊆ P part i := by
  intro u hu
  simp only [nbrIn, P, mem_filter, mem_univ, true_and] at hu ⊢
  exact hu.2
end Montgomery
