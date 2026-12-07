-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinWhittaker.prodEquiv_realEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:39:03.245821+00:00
-- url     : https://prove2.me/submissions/b0dc62ef-7e77-4078-accc-8deac3c88ff6

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_e7.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinEulerProduct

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
namespace GlobalTheory.CompanionTheory.RankinWhittaker
theorem _root_.solution (x : GL (Fin 2) ℝ) :
    AdelicGLn.prodEquiv ℚ 2 (realEmb x) = (GL2Classical.realInf x, 1) :=
  (AdelicGLn.prodEquiv ℚ 2).apply_symm_apply _
end GlobalTheory.CompanionTheory.RankinWhittaker
