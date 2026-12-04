-- Prove2me | Theorems.hex_0a.hex_70.Thm_GlobalTheory_PiTensorCommute_lift_sliceML_map_update
-- name    : GlobalTheory.PiTensorCommute.lift_sliceML_map_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:35:12.516858+00:00
-- url     : https://prove2.me/theorems/0a70dc79-2869-5d69-8126-46a3c65d67e9
-- title:
--   Pi Tensor Commute: lift slice ML map update
-- statement:
--   The Pi Tensor Commute construction uses the lift slice ML map update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L206-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemSpanTprodOfCommuteAtEachPlace.lean#L206-L215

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

theorem GlobalTheory.PiTensorCommute.lift_sliceML_map_update (ψ : ∀ σ, Module.Dual ℂ (M σ)) (τ : ι) (f : M τ →ₗ[ℂ] M τ)
    (y : PiTensorProduct ℂ M) :
    PiTensorProduct.lift (sliceML ψ τ)
        (PiTensorProduct.map (Function.update (fun σ => LinearMap.id) τ f) y) =
      f (PiTensorProduct.lift (sliceML ψ τ) y) := by sorry
