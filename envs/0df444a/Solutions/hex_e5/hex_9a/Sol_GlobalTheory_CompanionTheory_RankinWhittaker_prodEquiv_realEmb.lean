-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinWhittaker.prodEquiv_realEmb
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T09:07:22.801652+00:00
-- url     : https://prove2.me/submissions/61530c71-0c45-426e-bead-fb887511103e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_e7.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinEulerProduct
import Theorems.hex_d6.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_prodEquiv_realEmb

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
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3 Ad3.R
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinWhittaker
theorem solution (x : GL (Fin 2) ℝ) :
    AdelicGLn.prodEquiv ℚ 2 (realEmb x) = (GL2Classical.realInf x, 1) := by
  exact GroundTheory.Automorphic.GL2Classical.prodEquiv_realEmb x
