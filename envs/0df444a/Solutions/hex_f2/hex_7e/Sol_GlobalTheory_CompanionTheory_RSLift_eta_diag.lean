-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.eta_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:42.155985+00:00
-- url     : https://prove2.me/submissions/bad3d189-de71-48a9-82a8-b362fc74b7d1

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_75.hex_a8.Thm_GlobalTheory_CompanionTheory_RSLift_res_intCast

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
variable (χ : DirichletCharacter ℂ N)
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution (s : SL(2, ℤ)) :
    eta χ (finiteDiagonal ℚ 2 (Matrix.SpecialLinearGroup.mapGL ℚ s)) = (χ ((s 1 1 : ℤ) : ZMod N))⁻¹ := by
  rw [eta, finiteDiagonal_apply, mapGL_apply, map_intCast, res_intCast]
end GlobalTheory.CompanionTheory.RSLift
