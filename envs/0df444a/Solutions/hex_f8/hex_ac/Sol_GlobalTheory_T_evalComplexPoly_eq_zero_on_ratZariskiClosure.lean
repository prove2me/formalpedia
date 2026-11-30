-- Prove2me | solution 1 for GlobalTheory.T.evalComplexPoly_eq_zero_on_ratZariskiClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:10:59.537992+00:00
-- url     : https://prove2.me/submissions/655c1532-9a76-4d85-9987-d5afb621c1d2

import Mathlib
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvalComplexPolyEqZeroOnRatZariskiClosure
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EvalComplexPolyEqZeroOnRatZariskiClosureStatement
import Theorems.hex_09.hex_f6.Thm_GlobalTheory_ClassFin_evC_eq_zero_of_mem_pts_of_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) → ∀ f : MvPolynomial (ι × ι) ℂ, (∀ g ∈ Γ, evC f g = 0) → ∀ y ∈ pts Γ ℂ, evC f y = 0 := by
  first | exact @GlobalTheory.ClassFin.evC_eq_zero_of_mem_pts_of_stable | exact GlobalTheory.ClassFin.evC_eq_zero_of_mem_pts_of_stable | (intros; apply GlobalTheory.ClassFin.evC_eq_zero_of_mem_pts_of_stable <;> assumption)
end _root_.GlobalTheory.T
