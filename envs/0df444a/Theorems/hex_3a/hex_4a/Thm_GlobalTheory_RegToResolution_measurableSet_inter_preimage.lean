-- Prove2me | Theorems.hex_3a.hex_4a.Thm_GlobalTheory_RegToResolution_measurableSet_inter_preimage
-- name    : GlobalTheory.RegToResolution.measurableSet_inter_preimage
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:04.822794+00:00
-- url     : https://prove2.me/theorems/3a4a8043-c23f-4852-9f6f-d1d85ee822aa
-- title:
--   Reg To Resolution: measurable Set inter preimage
-- statement:
--   The Reg To Resolution construction uses the measurable Set inter preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L223-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L223-L237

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
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section

theorem GlobalTheory.RegToResolution.measurableSet_inter_preimage {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {g : (Fin m → ℂ) → (Fin m → ℂ)} (hg : ContinuousOn g U) {s : Set (Fin m → ℂ)}
    (hs : MeasurableSet s) : MeasurableSet (U ∩ g ⁻¹' s) := by sorry
