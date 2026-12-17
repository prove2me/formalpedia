-- Prove2me | Theorems.hex_05.hex_a8.Thm_GlobalTheory_MassConst_mInt_const
-- name    : GlobalTheory.MassConst.mInt_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:58:10.332074+00:00
-- url     : https://prove2.me/theorems/05a8fe37-acfc-52b3-ac94-42430d1c7b82
-- title:
--   Mass Const: m Int const
-- statement:
--   The Mass Const construction uses the m Int const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsInvariantUnderMetricChange.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsInvariantUnderMetricChange.lean#L23-L34

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsInvariantUnderMetricChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.MassConst
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.MassConst.mInt_const (A : FinHolAtlas e X) (Φ : Fin e → LocPot X) (a : ℝ) :
    mInt A Φ (fun _ => a) = a * mInt A Φ (fun _ => 1) := by sorry
