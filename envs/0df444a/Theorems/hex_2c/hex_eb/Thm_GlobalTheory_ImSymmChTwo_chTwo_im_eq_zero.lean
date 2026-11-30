-- Prove2me | Theorems.hex_2c.hex_eb.Thm_GlobalTheory_ImSymmChTwo_chTwo_im_eq_zero
-- name    : GlobalTheory.ImSymmChTwo.chTwo_im_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:59:32.695561+00:00
-- url     : https://prove2.me/theorems/2ceb8656-adcf-4560-8b7d-0d542d114205
-- title:
--   Im Symm Ch Two: ch Two im eq zero
-- statement:
--   The Im Symm Ch Two construction uses the ch Two im eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoImaginaryPartSymmetricZero.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoImaginaryPartSymmetricZero.lean#L60-L67

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtTwoOfDifferentiableOnOpenStatement
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ImSymmChTwo
open Complex ComplexConjugate

theorem GlobalTheory.ImSymmChTwo.chTwo_im_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {g : ℕ} {Z : E → Matrix (Fin g) (Fin g) ℂ} {W : Set E} {w : E}
    (hW : IsOpen W) (hw : w ∈ W) (hZ : ∀ i k, DifferentiableOn ℂ (fun x => Z x i k) W)
    (hS : ∀ x ∈ W, (Z x).IsSymm) (hu : IsUnit ((Z w).map fun c => ((c.im : ℝ) : ℂ)).det)
    (ξ₁ η₁ ξ₂ η₂ : E) :
    chTwo (fun x => (Z x).map fun c => ((c.im : ℝ) : ℂ)) w ξ₁ η₁ ξ₂ η₂ = 0 := by sorry
