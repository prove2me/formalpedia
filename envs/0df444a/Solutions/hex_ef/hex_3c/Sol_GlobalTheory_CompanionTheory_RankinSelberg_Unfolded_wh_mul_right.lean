-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.wh_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:00.34094+00:00
-- url     : https://prove2.me/submissions/3dfa6ef1-ef91-4b97-9ad2-d2f7c335ef2a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b8.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProduct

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
theorem _root_.solution {φ : G2 → ℂ} {r : G2} {u : ℂ} (h : ∀ g, φ (g * r) = u * φ g) (g : G2) :
    Wh φ (g * r) = u * Wh φ g := by
  unfold Wh
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, h, mul_assoc]
end GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
