-- Prove2me | solution 1 for GreedyUniformity.isIndependent_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:53:12.593389+00:00
-- url     : https://prove2.me/submissions/062b7614-a779-4411-af3b-5cf7d8c1c1db

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) {I J : Finset V}
    (hI : IsIndependent G I) (hJI : J ⊆ I) :
    IsIndependent G J := by
  intro u hu v hv
  exact hI (hJI hu) (hJI hv)
end GreedyUniformity
