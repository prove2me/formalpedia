-- Prove2me | Theorems.hex_1b.hex_ee.Thm_GlobalTheory_LevelIndexCompare_val_of_addVal
-- name    : GlobalTheory.LevelIndexCompare.val_of_addVal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:29:50.245179+00:00
-- url     : https://prove2.me/theorems/1bee18fa-2f7b-5c06-a712-0820442f810e
-- title:
--   Level Index Compare: val of add Val
-- statement:
--   The Level Index Compare construction uses the val of add Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L51-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L51-L98

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_d0.hex_34.Thm_Formalism_BasicNotions_D7_intW_dvr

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

theorem GlobalTheory.LevelIndexCompare.val_of_addVal (w : D.what₂.places.Pl) (r : LT.Ow D w) (n : ℕ)
    (h : (haveI := D.intW_dvr w; IsDiscreteValuationRing.addVal (LT.Ow D w) r) = (n : ℕ∞)) :
    D.what₂.places.val w (r : D.what₂.LL) = (((n : ℕ) : ℤ) : WithTop ℤ) := by sorry
