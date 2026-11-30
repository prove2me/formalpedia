-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.rankAll_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:17:49.181232+00:00
-- url     : https://prove2.me/submissions/af1b1b60-715f-4c86-8b96-96f65720bb5f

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
theorem _root_.solution : rankAll D u = D.duS u := by
  unfold rankAll D7.duS
  rw [Module.finrank_eq_card_basis ((D.fm u).lat 0).b, ← (D.fm u).Fi_zero, ← ((D.fm u).emb_basis 0).2,
    finrank_span_eq_card ((D.fm u).emb_basis 0).1]
end GlobalTheory.LevelIndexCompare
