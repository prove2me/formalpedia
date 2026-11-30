-- Prove2me | solution 1 for GlobalTheory.T.mem_span_ratPolysVanishing_of_autStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:31:48.204216+00:00
-- url     : https://prove2.me/submissions/c6b93636-075e-460d-9c73-9322c74addc3

import Mathlib
import Definitions.hex_e8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRatPolysVanishingOfAutStable
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRatPolysVanishingOfAutStableStatement
import Theorems.hex_45.hex_1b.Thm_GlobalTheory_ClassFin_mem_span_vanI_of_vanish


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) → ∀ f : MvPolynomial (ι × ι) ℂ, (∀ g ∈ Γ, evC f g = 0) → f ∈ Submodule.span ℂ ((MvPolynomial.map (algebraMap ℚ ℂ)) '' vanI Γ) := by
  first | exact @GlobalTheory.ClassFin.mem_span_vanI_of_vanish | exact GlobalTheory.ClassFin.mem_span_vanI_of_vanish | (intros; apply GlobalTheory.ClassFin.mem_span_vanI_of_vanish <;> assumption)
end _root_.GlobalTheory.T
