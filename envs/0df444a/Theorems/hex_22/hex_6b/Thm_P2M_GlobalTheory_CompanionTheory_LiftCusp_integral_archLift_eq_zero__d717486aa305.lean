-- Prove2me | Theorems.hex_22.hex_6b.Thm_P2M_GlobalTheory_CompanionTheory_LiftCusp_integral_archLift_eq_zero__d717486aa305
-- name    : P2M_GlobalTheory_CompanionTheory_LiftCusp_integral_archLift_eq_zero__d717486aa305
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:18.31816+00:00
-- url     : https://prove2.me/theorems/226b17b4-a02e-5e2e-9377-4a413203162c
-- title:
--   P2 M Global Theory Companion Theory Lift Cusp integral arch Lift eq zero  d717486aa305: P2 M Global Theory Companion Theory Lift Cusp integral arch Lift eq zero  d717486aa305
-- statement:
--   The P2 M Global Theory Companion Theory Lift Cusp integral arch Lift eq zero  d717486aa305 construction uses the P2 M Global Theory Companion Theory Lift Cusp integral arch Lift eq zero  d717486aa305 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L45-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspForm.lean#L45-L75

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

theorem P2M_GlobalTheory_CompanionTheory_LiftCusp_integral_archLift_eq_zero__d717486aa305 (f : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) k)
    {δ : GL (Fin 2) ℚ} (hδ : 0 < (δ.det.val : ℚ)) {M : ℕ} (hM : 0 < M) {s : SL(2, ℤ)}
    (hs : s ∈ Gamma1 N)
    (hreal : Matrix.SpecialLinearGroup.mapGL ℝ s * toReal δ = toReal δ * unipReal (M : ℝ))
    {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) :
    ∫ t in (0 : ℝ)..M, archLift k f (toReal δ * (unipReal t * h)) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«LiftCusp».«integral_archLift_eq_zero₁» := P2M_GlobalTheory_CompanionTheory_LiftCusp_integral_archLift_eq_zero__d717486aa305
