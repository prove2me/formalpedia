-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSLift.archLift_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:05.215553+00:00
-- url     : https://prove2.me/submissions/2f24acaa-6750-45a9-85df-060050f50b1d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
import Theorems.hex_bf.hex_df.Thm_GroundTheory_Automorphic_GL2Classical_archLift_eq_entryLift
import Theorems.hex_c0.hex_3e.Thm_GroundTheory_Automorphic_GL2Classical_contDiffAt_entryLift
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
namespace GlobalTheory.CompanionTheory.RSLift
theorem _root_.solution : ContinuousOn (archLift (k : ℤ) (f : UpperHalfPlane → ℂ)) {h | 0 < h.det.val} := by
  have hop : IsOpen {h : GL (Fin 2) ℝ | 0 < h.det.val} := isOpen_lt continuous_const
    (Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det)
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hF : DifferentiableOn ℂ ((f : UpperHalfPlane → ℂ) ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.1 f.holo'
  have hm : 0 < (x : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (x : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (x : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (x : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
    have : 0 < x.det.val := hx
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at this
  have h1 := (contDiffAt_entryLift (k : ℤ) hF hm).continuousAt
  have h2 : Continuous fun h : GL (Fin 2) ℝ => ((h : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ) :=
    Units.continuous_val
  have h3 : ContinuousAt (fun h : GL (Fin 2) ℝ =>
      entryLift (k : ℤ) ((f : UpperHalfPlane → ℂ) ∘ UpperHalfPlane.ofComplex) (h : Matrix (Fin 2) (Fin 2) ℝ)) x :=
    ContinuousAt.comp (f := fun h : GL (Fin 2) ℝ => ((h : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ)) h1 h2.continuousAt
  refine h3.congr ?_
  filter_upwards [hop.mem_nhds hx] with h hh
  exact (archLift_eq_entryLift _ _ hh).symm
end GlobalTheory.CompanionTheory.RSLift
