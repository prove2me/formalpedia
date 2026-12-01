-- Prove2me | solution 1 for GreedyUniformity.fibreCount_eq_card_filter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:46:07.792737+00:00
-- url     : https://prove2.me/submissions/736f6ece-f2c9-4716-9f56-aeffb8e5fe78

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) (I : Finset V) :
    fibreCount G I =
      ((vertexOrders (V := V)).filter fun l => greedyOutput G l = I).card := by
  rfl
end GreedyUniformity
