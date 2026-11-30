-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.diff_cZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:55:22.509137+00:00
-- url     : https://prove2.me/submissions/2cd5fb1d-fccf-4a0d-904b-fd522e4f182f

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {k : Type} [Field k] [Fintype k]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) : Differentiable ℂ (cZ ψ₀ β) := by
  haveI : Fintype (GL (Ix n) k) := Fintype.ofFinite _
  have hq : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hW : ∀ g : GL (Ix n) k, Differentiable ℂ (fun z => Wz ψ₀ β z g) := by
    intro g
    unfold Wz
    refine Differentiable.fun_sum (fun Y _ => ?_)
    refine Differentiable.const_mul ?_ _
    refine Differentiable.const_cpow ?_ (Or.inl hq)
    fun_prop
  unfold cZ sumG
  simp only [finsum_eq_sum_of_fintype]
  refine Differentiable.div_const ?_ _
  refine Differentiable.fun_sum (fun g _ => ?_)
  exact (hW g).const_mul _
end GlobalTheory.CompanionTheory.Jp.AltPf
