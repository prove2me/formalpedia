-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BottomRowCoordinates.detModulus_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:01:32.185157+00:00
-- url     : https://prove2.me/submissions/b1479ccf-a781-4fef-9efc-95f95a5c1677

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BottomRowCoordinates
theorem solution (a b : Jd) : Dt (dg2 a b) = md a * md b := by 
  have hdet : GeneralLinearGroup.det (dg2 a b) = a * b := by
    ext
    simp [dg2, Matrix.det_fin_two]
  simp [Dt, md, hdet, map_mul]
