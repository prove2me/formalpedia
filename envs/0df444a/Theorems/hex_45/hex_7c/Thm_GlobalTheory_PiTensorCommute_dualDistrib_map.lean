-- Prove2me | Theorems.hex_45.hex_7c.Thm_GlobalTheory_PiTensorCommute_dualDistrib_map
-- name    : GlobalTheory.PiTensorCommute.dualDistrib_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:30:23.979034+00:00
-- url     : https://prove2.me/theorems/457c3136-f9cd-5cd9-af2f-b9fe376d3687
-- title:
--   Pi Tensor Commute: dual Distrib map
-- statement:
--   The Pi Tensor Commute construction uses the dual Distrib map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L217-L223

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.PiTensorCommute
open Module
variable {ι : Type} [Fintype ι] [hdec : DecidableEq ι]
variable {M : ι → Type} [∀ σ, AddCommGroup (M σ)] [∀ σ, Module ℂ (M σ)]

theorem GlobalTheory.PiTensorCommute.dualDistrib_map (ψ : ∀ σ, Module.Dual ℂ (M σ)) (π : ∀ σ, M σ →ₗ[ℂ] M σ)
    (y : PiTensorProduct ℂ M) :
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ ψ) (PiTensorProduct.map π y) =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ fun σ => ψ σ ∘ₗ π σ) y := by sorry
