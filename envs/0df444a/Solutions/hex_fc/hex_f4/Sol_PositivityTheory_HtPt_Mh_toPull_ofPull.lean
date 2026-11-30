-- Prove2me | solution 1 for PositivityTheory.HtPt.Mh.toPull_ofPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:42:52.561074+00:00
-- url     : https://prove2.me/submissions/54bd431d-fbc1-4fc4-bc63-c7e18bc42578

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_7b.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhBase
import Definitions.hex_75.hex_70.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MhTorusA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mh
open scoped CategoryTheory.Obj
variable {S' S : Scheme.{0}} (x : S' ⟶ S) (G : Over S)
namespace PositivityTheory.HtPt.Mh
theorem _root_.solution {Y : Over S'} (y : Y ⟶ (Over.pullback x).obj G) : toPull x G (ofPull x G y) = y := by
  apply hom_ext_pull
  rw [toPull_fst]
  rfl
end PositivityTheory.HtPt.Mh
