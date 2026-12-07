-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ShimStep.exp_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:36.529189+00:00
-- url     : https://prove2.me/submissions/82fd35d9-2063-43de-b7d8-a83a77eb45bd

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ShimStep
namespace GlobalTheory.CompanionTheory.ShimStep
theorem _root_.solution {C₁ C₂ u : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hu : 0 ≤ u) :
    (C₁ * Real.exp (C₁ * u)) * (C₂ * Real.exp (C₂ * u)) ≤
      (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * u) := by
  have e : Real.exp (C₁ * u) * Real.exp (C₂ * u) = Real.exp ((C₁ + C₂) * u) := by
    rw [← Real.exp_add]; ring_nf
  have h12 := mul_nonneg h₁ h₂
  calc (C₁ * Real.exp (C₁ * u)) * (C₂ * Real.exp (C₂ * u))
      = (C₁ * C₂) * Real.exp ((C₁ + C₂) * u) := by rw [← e]; ring
    _ ≤ _ := by
      apply mul_le_mul (by linarith) _ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_right _ hu
      linarith
end GlobalTheory.CompanionTheory.ShimStep
