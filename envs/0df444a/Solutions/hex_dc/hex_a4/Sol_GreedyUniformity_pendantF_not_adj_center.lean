-- Prove2me | solution 1 for GreedyUniformity.pendantF_not_adj_center
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:58:57.124837+00:00
-- url     : https://prove2.me/submissions/2f00e2d6-eca0-4c8d-8177-dfadff018fb1

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_6d.hex_7c.Thm_GreedyUniformity_mem_pendantF_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution {y z w : V}
    (hw : w ∈ pendantF G y z) :
    ¬ G.Adj y w := by
  intro hadj
  have hwz : w ≠ z := (mem_pendantF_iff G).1 hw |>.1
  have hwL : w ∈ pendantLeaves G y z :=
    (mem_pendantLeaves_iff G).2 ⟨hwz, hadj⟩
  exact ((mem_pendantF_iff G).1 hw).2.2 hwL
end GreedyUniformity
