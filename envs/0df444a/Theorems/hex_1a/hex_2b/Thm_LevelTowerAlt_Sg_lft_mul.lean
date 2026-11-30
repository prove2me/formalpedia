-- Prove2me | Theorems.hex_1a.hex_2b.Thm_LevelTowerAlt_Sg_lft_mul
-- name    : LevelTowerAlt.Sg.lft_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:12:47.467102+00:00
-- url     : https://prove2.me/theorems/1a2bdad8-6617-42bd-8987-33126732c66b
-- title:
--   Sg: lft mul
-- statement:
--   The Sg construction uses the lft mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L164-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L164-L167

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}
variable {g : ℕ}

theorem LevelTowerAlt.Sg.lft_mul {P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ} (h : (fromCols P Pᴴᵀ).det ≠ 0) :
    lft P * P = 1 ∧ lft P * Pᴴᵀ = 0 := by sorry
