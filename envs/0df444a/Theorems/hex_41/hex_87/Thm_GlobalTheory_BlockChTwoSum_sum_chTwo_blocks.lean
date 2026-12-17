-- Prove2me | Theorems.hex_41.hex_87.Thm_GlobalTheory_BlockChTwoSum_sum_chTwo_blocks
-- name    : GlobalTheory.BlockChTwoSum.sum_chTwo_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:03:59.046004+00:00
-- url     : https://prove2.me/theorems/418747ea-621f-5d10-8b2d-a6d89d2de2e6
-- title:
--   Block Ch Two Sum: sum ch Two blocks
-- statement:
--   The Block Ch Two Sum construction uses the sum ch Two blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean#L32-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean#L32-L72

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Definitions.hex_4a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSumStatement
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZeroStatement
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCurvaturePeriodFormula
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.BlockChTwoSum
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.BlockChTwoSum.sum_chTwo_blocks {ι : Type} [Fintype ι] {μ : ι → ℕ} {g : ℕ} {W : Set E} {w : E}
    (Q : ∀ τ, E → Matrix (Fin (μ τ)) (Fin g) ℂ) {M : E → Matrix (Fin g) (Fin g) ℂ} (hW : IsOpen W) (hw : w ∈ W)
    (hQ : ∀ τ i l, DifferentiableOn ℂ (fun z => Q τ z i l) W) (hM : MContDiffAt 2 M w) (hp : (M w).PosDef)
    (hc : Fintype.card (Σ τ, Fin (μ τ)) = g) (hl : LinearIndependent ℂ (fun p : Σ τ, Fin (μ τ) => Q p.1 w p.2))
    (ho : ∀ z ∈ W, ∀ τ τ', τ ≠ τ' → Q τ z * M z * (Q τ' z)ᴴ = 0) :
    (∀ τ, MContDiffAt 2 (fun z => Q τ z * M z * (Q τ z)ᴴ) w ∧ IsUnit (Q τ w * M w * (Q τ w)ᴴ).det) ∧
      ∀ ξ₁ η₁ ξ₂ η₂ : E,
        ∑ τ, chTwo (fun z => Q τ z * M z * (Q τ z)ᴴ) w ξ₁ η₁ ξ₂ η₂ = chTwo M w ξ₁ η₁ ξ₂ η₂ := by sorry
