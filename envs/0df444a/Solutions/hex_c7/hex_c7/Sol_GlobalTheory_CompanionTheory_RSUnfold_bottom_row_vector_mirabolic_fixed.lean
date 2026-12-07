-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSUnfold.bottom_row_vector_mirabolic_fixed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:01:56.936611+00:00
-- url     : https://prove2.me/submissions/d4e6bcbb-72d2-4076-93dc-8f35222d1086

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold
theorem solution (α : ℚˣ) (b : ℚ) : e0 ᵥ* ((pp α b : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = e0 := by 
  ext j
  fin_cases j <;> simp [e0, pp, dg2, uni2, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
