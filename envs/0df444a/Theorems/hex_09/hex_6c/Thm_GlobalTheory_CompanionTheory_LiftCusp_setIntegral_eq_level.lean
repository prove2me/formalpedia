-- Prove2me | Theorems.hex_09.hex_6c.Thm_GlobalTheory_CompanionTheory_LiftCusp_setIntegral_eq_level
-- name    : GlobalTheory.CompanionTheory.LiftCusp.setIntegral_eq_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:22.984154+00:00
-- url     : https://prove2.me/theorems/096c24ff-64dd-5f30-8f66-a2f356f7cb26
-- title:
--   Lift Cusp: set Integral eq level
-- statement:
--   The Lift Cusp construction uses the set Integral eq level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L294-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L294-L343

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

theorem GlobalTheory.CompanionTheory.LiftCusp.setIntegral_eq_level {φ : AdelicGL ℚ 2 → ℂ}
    (hl : ∀ (γ : GL (Fin 2) ℚ) (g : AdelicGL ℚ 2), φ (diagonal ℚ 2 γ * g) = φ g)
    (h : GL (Fin 2) ℝ) {w : FiniteAdelicGL ℚ 2} {M : ℕ} [NeZero M]
    (hinv : ∀ y ∈ levelIdeal M, ∀ g', φ (g' * finEmb ℚ 2 (w⁻¹ * unipFin y * w)) = φ g') :
    ∫ x in fundamentalSet ℚ, φ (unipAdele x * (realEmb h * finEmb ℚ 2 w)) ∂adeleMeasure ℚ =
      levelConstant M • ∫ t in (0 : ℝ)..M, φ (realEmb (unipReal t * h) * finEmb ℚ 2 w) := by sorry
