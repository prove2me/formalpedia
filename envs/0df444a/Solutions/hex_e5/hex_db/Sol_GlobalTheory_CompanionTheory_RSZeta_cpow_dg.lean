-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.cpow_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:53.271715+00:00
-- url     : https://prove2.me/submissions/17ecc4d9-51eb-4b6a-8bce-f491b0c071b4

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_CompanionTheory_RSZeta_Dt_pos
import Theorems.hex_fc.hex_f0.Thm_GlobalTheory_CompanionTheory_RSZeta_Dt_dg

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
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution (s : ℂ) (z : Jd) (g : G2) :
    ((Dt (dg2 z z * g) : ℝ) : ℂ) ^ s = ((md z ^ 2 : ℝ) : ℂ) ^ s * ((Dt g : ℝ) : ℂ) ^ s := by
  rw [Dt_dg, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (Dt_pos g).le]
end GlobalTheory.CompanionTheory.RSZeta
