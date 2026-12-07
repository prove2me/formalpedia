-- Prove2me | solution 2 for GreedyUniformity.fibreCount_eq_card_filter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:19.722486+00:00
-- url     : https://prove2.me/submissions/8e39d763-b2db-4345-98c5-31387eb5a0d2

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
theorem solution (G : SimpleGraph V) (I : Finset V) :
    fibreCount G I =
      ((vertexOrders (V := V)).filter fun l => greedyOutput G l = I).card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
