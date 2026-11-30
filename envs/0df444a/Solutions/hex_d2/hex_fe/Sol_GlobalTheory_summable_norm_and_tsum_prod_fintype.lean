-- Prove2me | solution 1 for GlobalTheory.summable_norm_and_tsum_prod_fintype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:46:47.440415+00:00
-- url     : https://prove2.me/submissions/835e1cf9-de93-4c6d-b958-7356010e9eb7

import Mathlib
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndex
import Theorems.hex_1d.hex_1d.Thm_GlobalTheory_summable_norm_and_tsum_prod_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
namespace GlobalTheory
theorem _root_.solution (κ α : Type) [Fintype κ] (f : κ → α → ℂ)
    (hf : ∀ k, Summable fun a => ‖f k a‖) :
    (Summable fun m : κ → α => ‖∏ k, f k (m k)‖) ∧
      ∑' m : κ → α, ∏ k, f k (m k) = ∏ k, ∑' a, f k a := by
  set e := (Fintype.equivFin κ).symm
  obtain ⟨h1, h2⟩ := summable_norm_and_tsum_prod_fin α _ (fun k => f (e k)) fun k => hf _
  let E : (Fin (Fintype.card κ) → α) ≃ (κ → α) := e.arrowCongr (Equiv.refl α)
  have h : ∀ m : Fin (Fintype.card κ) → α, ∏ k, f k (E m k) = ∏ k, f (e k) (m k) := by
    intro m; rw [← e.prod_comp]; simp [E, Equiv.arrowCongr_apply]
  constructor
  · rw [← E.summable_iff]; simpa only [Function.comp_def, h] using h1
  · rw [← E.tsum_eq]; simp only [h]; rw [h2, ← e.prod_comp]
end GlobalTheory
