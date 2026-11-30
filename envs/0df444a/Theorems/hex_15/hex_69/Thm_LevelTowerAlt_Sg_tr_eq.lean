-- Prove2me | Theorems.hex_15.hex_69.Thm_LevelTowerAlt_Sg_tr_eq
-- name    : LevelTowerAlt.Sg.tr_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:23:33.289599+00:00
-- url     : https://prove2.me/theorems/1569be4e-770e-415d-a6da-819c96ff0e1c
-- title:
--   Sg: tr eq
-- statement:
--   The Sg construction uses the tr eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IsPshOfTangent.lean#L152-L155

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

theorem LevelTowerAlt.Sg.tr_eq (P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ) (H : Matrix (Fin g) (Fin g) ℂ) :
    (P * H * Pᴴ)ᵀ = Pᴴᵀ * Hᵀ * (Pᴴᵀ)ᴴ := by sorry
