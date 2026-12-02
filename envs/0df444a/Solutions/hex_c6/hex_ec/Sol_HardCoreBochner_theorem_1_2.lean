-- Prove2me | solution 1 for HardCoreBochner.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:24:21.025155+00:00
-- url     : https://prove2.me/submissions/87eaa830-86c8-401d-9886-e6ae47083c9d

import Definitions.hex_95.hex_27.Def_HardCoreBochner_Mmat
import Theorems.hex_95.hex_b4.Thm_HardCoreBochner_theorem_1_2_display
import Theorems.hex_29.hex_6a.Thm_HardCoreBochner_gap_equiv

section
namespace HardCoreBochner

open scoped BigOperators
open Matrix

theorem chk_theorem_1_2 {V : Type*} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (hμ : IsDownClosedLaw μ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM : ∀ σ, 0 < μ σ → ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (Mmat μ δ σ *ᵥ x)) (f : (V → Bool) → ℝ) :
    δ * var μ f ≤ ip μ f (fun σ => -gen μ f σ) := by
  refine (gap_equiv μ hμ δ).mp ?_ f
  intro g
  have h := (theorem_1_2_display μ hμ δ hδ0 hδ1 hM g).2
  have : ip μ g (fun σ => -gen μ g σ) = -ip μ g (gen μ g) := by
    unfold ip expect; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _; ring
  rw [this]; linarith

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_theorem_1_2 := @HardCoreBochner.chk_theorem_1_2
