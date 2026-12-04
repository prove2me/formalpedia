-- Prove2me | Theorems.hex_2d.hex_9a.Thm_GlobalTheory_FubiniStudyPot_smoothOn_halfLogNormSq
-- name    : GlobalTheory.FubiniStudyPot.smoothOn_halfLogNormSq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:51:15.824651+00:00
-- url     : https://prove2.me/theorems/2d9a04e9-4a1e-55a3-aac7-08d939d3687a
-- title:
--   Fubini Study Pot: smooth On half Log Norm Sq
-- statement:
--   The Fubini Study Pot construction uses the smooth On half Log Norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotential.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveAtlasPositivePotential.lean#L17-L30

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositiveStatement
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FubiniStudyPot
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff LinearAlgebra.Projectivization
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.FubiniStudyPot.smoothOn_halfLogNormSq (B : FinHolAtlas n Y) {N : ℕ} {W : Set Y} (G : Y → Fin N → ℂ)
    (hG : ∀ i, B.HoloOn W fun y => G y i) (h0 : ∀ y ∈ W, G y ≠ 0) :
    B.SmoothOn W (fun y => (1 / 2 : ℝ) * Real.log (∑ i, ‖G y i‖ ^ 2)) := by sorry
