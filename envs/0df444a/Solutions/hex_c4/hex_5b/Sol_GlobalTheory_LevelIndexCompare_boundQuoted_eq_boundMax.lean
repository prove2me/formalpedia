-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.boundQuoted_eq_boundMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:18:00.983878+00:00
-- url     : https://prove2.me/submissions/6408f105-8c85-4cd1-975e-d9584551f71b

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_LevelIndexCompare_tauOf_mem_tops
import Theorems.hex_a9.hex_07.Thm_GlobalTheory_LevelIndexCompare_boundMax_sub_boundQuoted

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
theorem _root_.solution (h : ∀ τ ∈ topsOf D.host D.eTau, (D.fm u).aTop τ = product_first_zeroth_parts.amax D u)
    (w : D.what₂.places.Pl) : boundQuoted_vp D u w = boundMax_vp D u w := by
  symm
  rw [← sub_eq_zero, boundMax_sub_boundQuoted, Finset.sum_eq_zero, mul_zero]
  intro v hv
  rw [h _ (tauOf_mem_tops hv), sub_self, zero_div]
end GlobalTheory.LevelIndexCompare
