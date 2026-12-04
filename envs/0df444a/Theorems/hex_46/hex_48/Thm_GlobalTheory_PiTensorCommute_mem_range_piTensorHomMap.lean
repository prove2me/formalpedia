-- Prove2me | Theorems.hex_46.hex_48.Thm_GlobalTheory_PiTensorCommute_mem_range_piTensorHomMap
-- name    : GlobalTheory.PiTensorCommute.mem_range_piTensorHomMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:23:08.909261+00:00
-- url     : https://prove2.me/theorems/46486897-dde2-5436-bea2-3cf53c6218a0
-- title:
--   Pi Tensor Commute: mem range pi Tensor Hom Map
-- statement:
--   The Pi Tensor Commute construction uses the mem range pi Tensor Hom Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L88-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L88-L116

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
variable {ι : Type} [Fintype ι]
variable {V W : ι → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)]
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]

theorem GlobalTheory.PiTensorCommute.mem_range_piTensorHomMap [∀ τ, FiniteDimensional ℂ (V τ)]
    (Q : PiTensorProduct ℂ V →ₗ[ℂ] PiTensorProduct ℂ W) :
    Q ∈ LinearMap.range (PiTensorProduct.piTensorHomMap :
      PiTensorProduct ℂ (fun σ => V σ →ₗ[ℂ] W σ) →ₗ[ℂ] _) := by sorry
