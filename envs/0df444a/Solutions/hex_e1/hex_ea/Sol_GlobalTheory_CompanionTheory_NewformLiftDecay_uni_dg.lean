-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.uni_dg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:00:24.958384+00:00
-- url     : https://prove2.me/submissions/4ec05c1c-c398-4b1f-8156-7898a17d5348

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
theorem solution {R : Type*} [CommRing R] (a : Rˣ) (x : R) :
    (uni2 x * dg2 a 1 : GL (Fin 2) R) = dg2 a 1 * uni2 (((a⁻¹ : Rˣ) : R) * x) := by
  apply Units.ext
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uni2, dg2, Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc, ha]
