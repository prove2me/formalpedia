-- Prove2me | solution 1 for Montgomery.nbrIn_blowUp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:55:41.255917+00:00
-- url     : https://prove2.me/submissions/272db66e-4ab1-410c-8f19-2fbb786c489e

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Theorems.hex_5b.hex_3b.Thm_Montgomery_blowUp_adj

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution {x : V} {i j : Fin r} (hj : j ≠ i) :
    nbrIn (blowUp G r) Prod.snd (x, i) j = G.neighborFinset x ×ˢ {j} := by
  ext ⟨y, l⟩
  simp only [nbrIn, mem_filter, mem_univ, true_and, blowUp_adj, mem_product,
    SimpleGraph.mem_neighborFinset, mem_singleton]
  constructor
  · rintro ⟨⟨_, h⟩, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨Ne.symm hj, h⟩, rfl⟩
end Montgomery
