-- Prove2me | solution 2 for GlobalTheory.LevelIndexCompare.outerClauses_of_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:21.004741+00:00
-- url     : https://prove2.me/submissions/0a4b4f09-b41b-4ac2-b6f5-bd83d204e6d2

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_e7.hex_ed.Thm_GlobalTheory_LevelIndexCompare_outerClauses_of_indexAtLevel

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : IndexAtLevelFam Fm) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), (Fm.L x i).TuGe →
      product_first_zeroth_parts.HidaSetting (Fm.D x i) u → OuterClauses (Fm.D x i) u := by
  obtain ⟨x0, h⟩ := h
  refine ⟨max x0 (Fm.x1 + 1), fun x hx i u hT hS => outerClauses_of_indexAtLevel _ u hS
    (h x ((le_max_left _ _).trans hx) ?_ i hT u)⟩
  have := (le_max_right _ _).trans hx
  linarith
end GlobalTheory.LevelIndexCompare
