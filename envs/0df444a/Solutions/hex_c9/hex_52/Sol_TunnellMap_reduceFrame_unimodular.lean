-- Prove2me | solution 1 for TunnellMap.reduceFrame_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:24:26.335255+00:00
-- url     : https://prove2.me/submissions/ff389c52-8be6-43f2-811a-3ecc078fa849

import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_81.hex_3e.Def_TunnellMap_ReducedBasisBound
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Theorems.hex_6b.hex_22.Thm_TunnellMap_frame_change_unimodular


set_option autoImplicit true
open TunnellMap
open OrderedGenerator
variable {p : Triple}
namespace TunnellMap
theorem _root_.solution (F : OrthogonalFrame p) (hp : p ≠ ⟨0, 0, 0⟩) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧
      (reduceFrame F).e₁ = span2 a b F.e₁ F.e₂ ∧
      (reduceFrame F).e₂ = span2 c d F.e₁ F.e₂ :=
  frame_change_unimodular F (reduceFrame F) hp
end TunnellMap
