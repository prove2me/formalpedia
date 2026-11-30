-- Prove2me | Theorems.hex_3a.hex_9a.Thm_GlobalTheory_Kg_gd_eq_gdR
-- name    : GlobalTheory.Kg.gd_eq_gdR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:14.924397+00:00
-- url     : https://prove2.me/theorems/3a9ac341-fa0e-4317-9f23-ecd74f082673
-- title:
--   Kg: gd eq gd R
-- statement:
--   The Kg construction uses the gd eq gd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAlgLowZero.lean#L63-L65

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_ab.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgLowZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS Matrix
open GlobalTheory GlobalTheory.Kg

theorem GlobalTheory.Kg.gd_eq_gdR {P M : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup M] [Module ℂ M] [Module ℝ M]
    [IsScalarTower ℝ ℂ M] (L : P →ₗ[ℝ] Module.End ℂ M) {q : ℕ} (f : P [⋀^Fin q]→ₗ[ℝ] M) :
    GlobalTheory.BorelCoh.gd L f = gdR L f := by sorry
