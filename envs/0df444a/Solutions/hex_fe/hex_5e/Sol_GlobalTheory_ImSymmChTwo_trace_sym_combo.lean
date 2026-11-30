-- Prove2me | solution 1 for GlobalTheory.ImSymmChTwo.trace_sym_combo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:02.690403+00:00
-- url     : https://prove2.me/submissions/75895c9d-017d-44ea-b300-538615598aba

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtTwoOfDifferentiableOnOpenStatement
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZero
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ImSymmChTwo
open Complex ComplexConjugate
namespace GlobalTheory.ImSymmChTwo
theorem _root_.solution {n : Type} [Fintype n] {P A₁ A₂ B₁ B₂ : Matrix n n ℂ}
    (hP : Pᵀ = P) (hA₁ : A₁ᵀ = A₁) (hA₂ : A₂ᵀ = A₂) (hB₁ : B₁ᵀ = B₁) (hB₂ : B₂ᵀ = B₂) :
    (P * B₁ * P * A₁ * (P * B₂ * P * A₂)).trace + (P * B₂ * P * A₂ * (P * B₁ * P * A₁)).trace
      - (P * B₂ * P * A₁ * (P * B₁ * P * A₂)).trace
      - (P * B₁ * P * A₂ * (P * B₂ * P * A₁)).trace = 0 := by
  have e1 : (P * B₂ * P * A₂ * (P * B₁ * P * A₁)).trace =
      (P * B₁ * P * A₁ * (P * B₂ * P * A₂)).trace := trace_mul_comm _ _
  have e2 : (P * B₁ * P * A₂ * (P * B₂ * P * A₁)).trace =
      (P * B₂ * P * A₁ * (P * B₁ * P * A₂)).trace := trace_mul_comm _ _
  have e3 : (P * B₂ * P * A₁ * (P * B₁ * P * A₂)).trace =
      (P * B₁ * P * A₁ * (P * B₂ * P * A₂)).trace := by
    rw [← trace_transpose]
    simp only [transpose_mul, hP, hA₁, hA₂, hB₁, hB₂, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, e3]; ring
end GlobalTheory.ImSymmChTwo
