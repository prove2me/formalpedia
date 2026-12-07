-- Prove2me | Theorems.hex_1a.hex_8e.Thm_GlobalTheory_CompanionTheory_RSLift_form_apply
-- name    : GlobalTheory.CompanionTheory.RSLift.form_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:34.226411+00:00
-- url     : https://prove2.me/theorems/1a8e1b15-8fa8-501f-9090-0cc756b31a23
-- title:
--   RSLift: form apply
-- statement:
--   The RSLift construction uses the form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L277-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L277-L294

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
variable {k : ℕ} {χ : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) (k : ℤ)} {a : ℕ → ℂ}

theorem GlobalTheory.CompanionTheory.RSLift.form_apply (hf : IsForm k N χ f a) {s : SL(2, ℤ)} (hs : s ∈ Gamma0 N) (z : UpperHalfPlane) :
    (f : UpperHalfPlane → ℂ) (Matrix.SpecialLinearGroup.mapGL ℝ s • z) =
      χ ((s 1 1 : ℤ) : ZMod N) * UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ s) (z : ℂ) ^ (k : ℤ) *
        (f : UpperHalfPlane → ℂ) z := by sorry
