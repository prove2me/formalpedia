-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_const_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:38:37.526512+00:00
-- url     : https://prove2.me/submissions/1b0f8995-8b28-4ab0-8ef1-a953b042e95c

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_79.hex_fa.Thm_PriorAgnosticAgg_RegGen_diag_band
import Theorems.hex_0b.hex_e3.Thm_PriorAgnosticAgg_corollary_4_2
universe u
namespace PriorAgnosticAgg

theorem RegGen_const_iff_aux :
    (∀ f : ℝ → ℝ → ℝ, RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal) → f (1 / 2) (1 / 2) = 1 / 2) ∧
      ∀ c : ℝ, RegGen.{u} (fun _ _ => c) = ((1 / 4 : ℝ) : EReal) ↔ c = 1 / 2 := by
  have key : ∀ f : ℝ → ℝ → ℝ, RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal) → f (1 / 2) (1 / 2) = 1 / 2 := by
    intro f hf
    have := RegGen_diag_band.{u} f hf (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at this
    linarith [this.1, this.2]
  refine ⟨key, fun c => ⟨fun h => key (fun _ _ => c) h.le, ?_⟩⟩
  rintro rfl
  exact (corollary_4_2.{u}).2

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ f : ℝ → ℝ → ℝ, RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal) → f (1 / 2) (1 / 2) = 1 / 2) ∧
      ∀ c : ℝ, RegGen.{u} (fun _ _ => c) = ((1 / 4 : ℝ) : EReal) ↔ c = 1 / 2 :=
  RegGen_const_iff_aux.{u}
