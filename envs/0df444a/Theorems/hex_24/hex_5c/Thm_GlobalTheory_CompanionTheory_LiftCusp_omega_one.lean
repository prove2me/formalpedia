-- Prove2me | Theorems.hex_24.hex_5c.Thm_GlobalTheory_CompanionTheory_LiftCusp_omega_one
-- name    : GlobalTheory.CompanionTheory.LiftCusp.omega_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:28.870694+00:00
-- url     : https://prove2.me/theorems/245c7bfe-c23f-506d-8ee1-8eb08c9e5c26
-- title:
--   Lift Cusp: omega one
-- statement:
--   The Lift Cusp construction uses the omega one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L271-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L271-L286

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftCusp
open GroundTheory.Automorphic GroundTheory.Automorphic.GL2Classical GroundTheory.Automorphic.AutomorphicForm
open AdelicGLn GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GlobalTheory.CompanionTheory.LiftCusp.omega_one {χ : DirichletCharacter ℂ N} {ω : HeckeCharacter ℚ} (hω : Ad3.R.Om N χ ω)
    {u : FiniteAdelicGL ℚ 2} (h1 : (u : Matrix (Fin 2) (Fin 2) 𝔸f) 1 1 - 1 ∈ levelIdeal N) {d : 𝔸fˣ}
    (hord : ∀ v, GroundTheory.LocalField.ord ((Ad3.R.lf v d : (Ad3.Qv v)ˣ) : Ad3.Qv v) = 0)
    (hd : ∀ v, Ad3.pOf v ∣ N → ((Ad3.R.lf v d : (Ad3.Qv v)ˣ) : Ad3.Qv v) = GodementSection.glAt v u 1 1) :
    (ω.toIdele (IdeleGroup.ofFinite d) : ℂ) = 1 := by sorry
