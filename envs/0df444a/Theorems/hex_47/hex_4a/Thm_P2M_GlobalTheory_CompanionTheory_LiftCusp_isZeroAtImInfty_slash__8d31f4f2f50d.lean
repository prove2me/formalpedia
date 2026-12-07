-- Prove2me | Theorems.hex_47.hex_4a.Thm_P2M_GlobalTheory_CompanionTheory_LiftCusp_isZeroAtImInfty_slash__8d31f4f2f50d
-- name    : P2M_GlobalTheory_CompanionTheory_LiftCusp_isZeroAtImInfty_slash__8d31f4f2f50d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:17.534795+00:00
-- url     : https://prove2.me/theorems/474ad6df-e5d0-5e09-88d0-09281a07a08d
-- title:
--   P2 M Global Theory Companion Theory Lift Cusp is Zero At Im Infty slash  8d31f4f2f50d: P2 M Global Theory Companion Theory Lift Cusp is Zero At Im Infty slash  8d31f4f2f50d
-- statement:
--   The P2 M Global Theory Companion Theory Lift Cusp is Zero At Im Infty slash  8d31f4f2f50d construction uses the P2 M Global Theory Companion Theory Lift Cusp is Zero At Im Infty slash  8d31f4f2f50d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L22-L29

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

theorem P2M_GlobalTheory_CompanionTheory_LiftCusp_isZeroAtImInfty_slash__8d31f4f2f50d (f : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k) (δ : GL (Fin 2) ℚ) :
    IsZeroAtImInfty ((f : ℍ → ℂ) ∣[k] toReal δ) := by sorry

alias «GlobalTheory».«CompanionTheory».«LiftCusp».«isZeroAtImInfty_slash₁» := P2M_GlobalTheory_CompanionTheory_LiftCusp_isZeroAtImInfty_slash__8d31f4f2f50d
