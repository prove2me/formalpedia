-- Prove2me | solution 1 for GreedyUniformity.fibreCount_mixedSpiderNoncenter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:16:57.066073+00:00
-- url     : https://prove2.me/submissions/1a894423-9475-4692-ac54-a1f9af59deb7

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Theorems.hex_95.hex_7c.Thm_GreedyUniformity_fibre_mixedSpiderNoncenter_eq_sdiff
public import Theorems.hex_77.hex_0c.Thm_GreedyUniformity_mixedSpiderExceptionalOrders_subset_orientationOrders

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (hl : 0 < l) (S : Finset (Fin k)) :
    fibreCount (mixedSpider k l) (mixedSpiderNoncenterSet (l := l) S) =
      (mixedSpiderOrientationOrders (l := l) S).card -
        (mixedSpiderExceptionalOrders (l := l) S).card := by
  unfold fibreCount
  rw [fibre_mixedSpiderNoncenter_eq_sdiff hl S]
  exact Finset.card_sdiff_of_subset
    (mixedSpiderExceptionalOrders_subset_orientationOrders S)
end GreedyUniformity
