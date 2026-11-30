-- Prove2me | Theorems.hex_36.hex_d3.Thm_GlobalTheory_FlatTopPower_wedgePow_eq_zero_of_not_linearIndependent
-- name    : GlobalTheory.FlatTopPower.wedgePow_eq_zero_of_not_linearIndependent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:36:58.054875+00:00
-- url     : https://prove2.me/theorems/36d38448-23a6-414a-8108-1262ff4305ae
-- title:
--   Flat Top Power: wedge Pow eq zero of not linear Independent
-- statement:
--   The Flat Top Power construction uses the wedge Pow eq zero of not linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean#L66-L68

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTopPower
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

theorem GlobalTheory.FlatTopPower.wedgePow_eq_zero_of_not_linearIndependent (α : T [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ)
    (v : Fin k × Fin 2 → T) (hv : ¬ LinearIndependent ℝ v) : wedgePow α k v = 0 := by sorry
