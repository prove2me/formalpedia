-- Prove2me | solution 2 for GlobalTheory.PiTensorCommute.sliceML_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:06.358666+00:00
-- url     : https://prove2.me/submissions/48dc133b-1146-4b11-9188-a333e7bde41b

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
theorem solution (ψ : ∀ σ, Module.Dual ℂ (M σ)) (τ : ι) (t : ∀ σ, M σ) :
    sliceML ψ τ t = (∏ σ ∈ Finset.univ.erase τ, ψ σ (t σ)) • t τ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
