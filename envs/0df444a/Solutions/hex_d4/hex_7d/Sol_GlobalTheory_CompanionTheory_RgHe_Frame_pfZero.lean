-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgHe.Frame.pfZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:16:32.737515+00:00
-- url     : https://prove2.me/submissions/3bdb4535-a2a0-4917-b5f8-67b1fe5fa88f

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_f1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentity
import Theorems.hex_b3.hex_4d.Thm_GlobalTheory_CompanionTheory_RgHe_Frame_prod_eq_partial_fraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHe GlobalTheory.CompanionTheory.RgHe.Frame
open Polynomial
namespace GlobalTheory.CompanionTheory.RgHe.Frame
theorem _root_.solution {m : ℕ} (d : Fin (m + 1) → ℝ) (d' : Fin m → ℝ)
    (hinj : Function.Injective (Sum.elim d d')) (i : Fin (m + 1)) :
    d i - pfX d d' + ∑ j, pfR d d' j / (d i - d' j) = 0 := by
  have hd' : Function.Injective d' := fun a b h =>
    Sum.inr_injective (hinj (by simpa using h))
  have hne : ∀ j, d i - d' j ≠ 0 := fun j => sub_ne_zero.mpr fun h => by
    simpa using hinj (a₁ := Sum.inl i) (a₂ := Sum.inr j) (by simpa using h)
  have hQ : ∏ j, (d i - d' j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne j
  have h := congrArg (eval (d i)) (prod_eq_partial_fraction d d' hd')
  simp only [eval_add, eval_sub, eval_mul, eval_prod, eval_X, eval_C, eval_finset_sum] at h
  rw [Finset.prod_eq_zero (mem_univ i) (sub_self _)] at h
  have hsum : ∀ j, pfR d d' j * ∏ k ∈ univ.erase j, (d i - d' k) =
      (pfR d d' j / (d i - d' j)) * ∏ k, (d i - d' k) := by
    intro j
    rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    field_simp [hne j]
  simp only [hsum, ← Finset.sum_mul] at h
  rw [← add_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hQ
end GlobalTheory.CompanionTheory.RgHe.Frame
