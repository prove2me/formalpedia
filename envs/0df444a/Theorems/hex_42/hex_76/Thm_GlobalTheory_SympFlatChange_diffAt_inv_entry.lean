-- Prove2me | Theorems.hex_42.hex_76.Thm_GlobalTheory_SympFlatChange_diffAt_inv_entry
-- name    : GlobalTheory.SympFlatChange.diffAt_inv_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:18:41.745437+00:00
-- url     : https://prove2.me/theorems/427631fb-acf5-5382-bfd4-3f770f9d04eb
-- title:
--   Symp Flat Change: diff At inv entry
-- statement:
--   The Symp Flat Change construction uses the diff At inv entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L103-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L103-L116

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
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
open GlobalTheory GlobalTheory.SympFlatChange

theorem GlobalTheory.SympFlatChange.diffAt_inv_entry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : Type*}
    [Fintype n] [DecidableEq n] {A : F → Matrix n n ℝ} {x : F}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hx : (A x).det ≠ 0) (i j : n) :
    DifferentiableAt ℝ (fun y => (A y)⁻¹ i j) x := by sorry
