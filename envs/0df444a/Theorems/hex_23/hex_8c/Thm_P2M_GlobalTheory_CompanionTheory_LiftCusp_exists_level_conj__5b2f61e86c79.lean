-- Prove2me | Theorems.hex_23.hex_8c.Thm_P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_level_conj__5b2f61e86c79
-- name    : P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_level_conj__5b2f61e86c79
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:03.655215+00:00
-- url     : https://prove2.me/theorems/238c8312-2a90-5f64-9b92-e007f1322986
-- title:
--   P2 M Global Theory Companion Theory Lift Cusp exists level conj  5b2f61e86c79: P2 M Global Theory Companion Theory Lift Cusp exists level conj  5b2f61e86c79
-- statement:
--   The P2 M Global Theory Companion Theory Lift Cusp exists level conj  5b2f61e86c79 construction uses the P2 M Global Theory Companion Theory Lift Cusp exists level conj  5b2f61e86c79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L168-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L168-L178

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
variable (N)

theorem P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_level_conj__5b2f61e86c79 (w : FiniteAdelicGL ℚ 2) : ∃ M : ℕ, 0 < M ∧ ∀ y ∈ levelIdeal M,
    w⁻¹ * unipFin y * w ∈ Gamma0Level N ∧
      ((w⁻¹ * unipFin y * w : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) 1 1 - 1 ∈ levelIdeal N := by sorry

alias «GlobalTheory».«CompanionTheory».«LiftCusp».«exists_level_conj₁» := P2M_GlobalTheory_CompanionTheory_LiftCusp_exists_level_conj__5b2f61e86c79
