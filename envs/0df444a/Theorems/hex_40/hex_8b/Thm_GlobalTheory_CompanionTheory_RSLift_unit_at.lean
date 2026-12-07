-- Prove2me | Theorems.hex_40.hex_8b.Thm_GlobalTheory_CompanionTheory_RSLift_unit_at
-- name    : GlobalTheory.CompanionTheory.RSLift.unit_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:12.578995+00:00
-- url     : https://prove2.me/theorems/408b4bf6-ec33-50e4-b737-1418074867b3
-- title:
--   RSLift: unit at
-- statement:
--   The RSLift construction uses the unit at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L480-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L480-L486

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}

theorem GlobalTheory.CompanionTheory.RSLift.unit_at {d : 𝔸fˣ} (hd : d ∈ IdeleGroup.finiteLevel 0) (v : Pl) :
    (d : 𝔸f) v ∈ v.adicCompletionIntegers ℚ ∧ ((d⁻¹ : 𝔸fˣ) : 𝔸f) v ∈ v.adicCompletionIntegers ℚ := by sorry
