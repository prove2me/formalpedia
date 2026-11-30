-- Prove2me | Theorems.hex_41.hex_eb.Thm_GlobalTheory_TruncCoord_padZero_truncCoord
-- name    : GlobalTheory.TruncCoord.padZero_truncCoord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:21:36.837862+00:00
-- url     : https://prove2.me/theorems/41eb4594-b34f-4dce-a309-fffbbbf2579e
-- title:
--   Trunc Coord: pad Zero trunc Coord
-- statement:
--   The Trunc Coord construction uses the pad Zero trunc Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L29-L34

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TruncCoord
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section

theorem GlobalTheory.TruncCoord.padZero_truncCoord {n d : ℕ} (v : Fin d → ℂ) (hv : ∀ k : Fin d, n ≤ (k : ℕ) → v k = 0) :
    padZero n d (truncCoord n d v) = v := by sorry
