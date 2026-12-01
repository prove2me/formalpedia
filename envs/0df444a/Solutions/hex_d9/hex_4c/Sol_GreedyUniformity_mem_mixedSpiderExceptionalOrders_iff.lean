-- Prove2me | solution 1 for GreedyUniformity.mem_mixedSpiderExceptionalOrders_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:13:34.388395+00:00
-- url     : https://prove2.me/submissions/c9ee8b02-9384-40a6-b2e8-2be76caa1462

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Theorems.hex_68.hex_5f.Thm_GreedyUniformity_mem_mixedSpiderFirstCenterPatternOrders_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    {S : Finset (Fin k)} {order : List (MixedSpiderVertex k l)} :
    order ∈ mixedSpiderExceptionalOrders (l := l) S ↔
      IsVertexOrder order ∧
        firstInFinset (mixedSpiderRelevant (l := l) S)
          (mixedSpiderRelevant_nonempty S) order = center ∧
        mixedSpiderArmPattern order = S := by
  exact mem_mixedSpiderFirstCenterPatternOrders_iff
end GreedyUniformity
