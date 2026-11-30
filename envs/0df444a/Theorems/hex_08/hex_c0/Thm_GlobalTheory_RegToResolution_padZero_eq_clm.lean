-- Prove2me | Theorems.hex_08.hex_c0.Thm_GlobalTheory_RegToResolution_padZero_eq_clm
-- name    : GlobalTheory.RegToResolution.padZero_eq_clm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:47.364845+00:00
-- url     : https://prove2.me/theorems/08c0a8e6-f779-5a14-9cf5-2c07c30ceeb7
-- title:
--   Reg To Resolution: pad Zero eq clm
-- statement:
--   The Reg To Resolution construction uses the pad Zero eq clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L145-L149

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

theorem GlobalTheory.RegToResolution.padZero_eq_clm (n d : ℕ) : padZero n d = ⇑(ContinuousLinearMap.pi fun k : Fin d =>
    if h : (k : ℕ) < n then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) (⟨k, h⟩ : Fin n)
    else (0 : (Fin n → ℂ) →L[ℂ] ℂ)) := by sorry
