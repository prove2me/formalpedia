-- Prove2me | solution 1 for GreedyUniformity.uniformFibres_iff_greedyLawEqUniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:00:52.424679+00:00
-- url     : https://prove2.me/submissions/1abdf825-7bb1-4c5a-9e1a-f6f1638f419b

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_2f.hex_b6.Thm_GreedyUniformity_uniformFibres_implies_greedyLawEqUniform
public import Theorems.hex_99.hex_9b.Thm_GreedyUniformity_greedyLawEqUniform_implies_uniformFibres

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) :
    UniformFibres G ↔ GreedyLawEqUniform G :=
  ⟨uniformFibres_implies_greedyLawEqUniform G,
    greedyLawEqUniform_implies_uniformFibres G⟩
end GreedyUniformity
