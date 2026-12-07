-- Prove2me | Theorems.hex_0e.hex_fa.Thm_GlobalTheory_CompanionTheory_RSLift_om_eq_eta
-- name    : GlobalTheory.CompanionTheory.RSLift.om_eq_eta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:45.76765+00:00
-- url     : https://prove2.me/theorems/0efa1cba-5706-573f-9122-5314a45b709b
-- title:
--   RSLift: om eq eta
-- statement:
--   The RSLift construction uses the om eq eta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L343-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L343-L358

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
variable {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ}

theorem GlobalTheory.CompanionTheory.RSLift.om_eq_eta (hω : Om N χ ω) {u : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) (d : 𝔸fˣ)
    (h1 : ∀ v, ord (lf v d : Qv v) = 0)
    (h2 : ∀ v, pOf v ∣ N → (lf v d : Qv v) = glAt v u 1 1) :
    (ω.toIdele (IdeleGroup.ofFinite d) : ℂ) = eta χ u := by sorry
