-- Prove2me | solution 1 for Nikodym.MultiQuad.sqrt_prod_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:28:14.546606+00:00
-- url     : https://prove2.me/submissions/3050fd68-24aa-4170-a24e-c6a1f30340f9

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (T : Finset (Fin m)) :
    Real.sqrt (∏ j ∈ T, (r j : ℝ)) ≤ ∏ j, (r j : ℝ) := by
  have h1 : (1 : ℝ) ≤ ∏ j ∈ T, (r j : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast one_le_prod' fun j _ ↦ (hr1 j).le
  have h2 : ∏ j ∈ T, (r j : ℝ) ≤ ∏ j, (r j : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_prod]
    exact_mod_cast prod_le_prod_of_subset_of_one_le' (subset_univ T) fun j _ _ ↦ (hr1 j).le
  calc Real.sqrt (∏ j ∈ T, (r j : ℝ)) ≤ ∏ j ∈ T, (r j : ℝ) := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
    _ ≤ ∏ j, (r j : ℝ) := h2
end Nikodym.MultiQuad
