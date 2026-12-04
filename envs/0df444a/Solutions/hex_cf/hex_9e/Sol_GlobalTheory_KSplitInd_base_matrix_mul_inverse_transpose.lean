-- Prove2me | solution 1 for GlobalTheory.KSplitInd.base_matrix_mul_inverse_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:22:56.161218+00:00
-- url     : https://prove2.me/submissions/fac1eed3-1514-4ec4-b105-a3ea917cc48e

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_be.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhat
import Definitions.hex_c9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeft
import Theorems.hex_27.hex_bb.Thm_GlobalTheory_KSplitInd_transpose_mul_base_matrix
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_32.hex_6e.Thm_GlobalTheory_SplitFlip_invT_inv_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
noncomputable section
open GlobalTheory GlobalTheory.KSplitInd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A A' D : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D]
namespace GlobalTheory.KSplitInd
theorem _root_.solution (σ : A ⊕ A' ≃ D) (b : GL D k) (g : GL A k) (d : GL A' k) (N : Matrix A A' k)
    (hb : b.val.submatrix σ σ = fromBlocks g.val N 0 d.val) : X0 k σ * (invT b).val = (invT g).val * X0 k σ := by
  have h1 : (invT g).val * g.valᵀ = 1 := by rw [← invT_inv_val]; exact Units.mul_inv _
  have h2 : b.valᵀ * (invT b).val = 1 := by rw [← invT_inv_val]; exact Units.inv_mul _
  calc X0 k σ * (invT b).val = (invT g).val * g.valᵀ * X0 k σ * (invT b).val := by rw [h1, Matrix.one_mul]
    _ = (invT g).val * (X0 k σ * b.valᵀ) * (invT b).val := by
        rw [← transpose_mul_base_matrix σ b g d N hb, Matrix.mul_assoc (invT g).val]
    _ = (invT g).val * X0 k σ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
end GlobalTheory.KSplitInd
