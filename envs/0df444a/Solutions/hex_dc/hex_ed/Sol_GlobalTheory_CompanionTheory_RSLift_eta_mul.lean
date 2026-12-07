-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.eta_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:20.313466+00:00
-- url     : https://prove2.me/submissions/176c2d27-2fc3-42a6-8c46-97299b807322

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_be.hex_47.Thm_GlobalTheory_CompanionTheory_RSLift_res_add_mul
import Theorems.hex_6e.hex_58.Thm_GlobalTheory_CompanionTheory_RSLift_entry_int
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
theorem _root_.solution {u u' : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) (hu' : u' ∈ Gamma0Level N) :
    eta χ (u * u') = eta χ u * eta χ u' := by
  rw [eta, eta, eta, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    res_add_mul hu.2 (entry_int hu' 0 1) (entry_int hu 1 1) (entry_int hu' 1 1), map_mul, mul_inv]
end GlobalTheory.CompanionTheory.RSLift
