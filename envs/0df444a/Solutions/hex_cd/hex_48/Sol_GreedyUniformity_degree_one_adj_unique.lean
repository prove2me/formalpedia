-- Prove2me | solution 1 for GreedyUniformity.degree_one_adj_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:55:59.3895+00:00
-- url     : https://prove2.me/submissions/3fc7e2b3-8389-46d9-be5c-cde29dda0bde

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution {w y t : V}
    (hdeg : G.degree w = 1) (hwy : G.Adj w y) (hwt : G.Adj w t) :
    t = y := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hdeg
  rcases hdeg with ⟨a, ha, huniq⟩
  exact (huniq t hwt).trans (huniq y hwy).symm
end GreedyUniformity
