-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.cdet_dg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:56:35.931615+00:00
-- url     : https://prove2.me/submissions/790d20ba-475a-4d4d-b912-c5856f429a17

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
theorem solution (c : HeckeCharacter ℚ) (z : Jd) (hz : c.toIdele z = 1) (g : G2) : cdet c (dg2 z z * g) = cdet c g := by 
  have hdet : GeneralLinearGroup.det (dg2 z z * g) = z * z * GeneralLinearGroup.det g := by
    rw [map_mul]
    congr 1
    ext
    simp [dg2, Matrix.det_fin_two]
  simp [cdet, hdet, map_mul, hz]
