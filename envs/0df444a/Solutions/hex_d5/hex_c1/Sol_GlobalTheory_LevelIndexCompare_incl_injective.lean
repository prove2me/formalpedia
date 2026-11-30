-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.incl_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:17:42.192158+00:00
-- url     : https://prove2.me/submissions/a4d2f36a-3b2c-41e1-b9e3-c6acde5b9fe0

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.LevelIndexCompare
theorem _root_.solution (w : D.what₂.places.Pl) : Function.Injective (incl D u w) :=
  fun _ _ h => Subtype.ext (congrArg (fun y : (D.fm u).ramSub => (y : LT.Vl D u 0)) h)
end GlobalTheory.LevelIndexCompare
