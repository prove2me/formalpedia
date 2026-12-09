-- Prove2me | solution 1 for Cycbp.Arc_finish
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T08:00:48.214184+00:00
-- url     : https://prove2.me/submissions/a76c4150-d79e-4fe0-863c-1db0d3c92076

import Definitions.hex_f1.hex_36.Def_Cycbp_ChordA
import Theorems.hex_22.hex_c6.Thm_Cycbp_stepA
import Theorems.hex_d8.hex_16.Thm_Cycbp_stepA_last
import Theorems.hex_0a.hex_77.Thm_Cycbp_stepL

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
variable {k : ℕ}

/-- From `Arc(i₀)` (`j` odd, `k` odd, `2 i₀ + 1 ≥ j`, `j + 2 i₀ + 2 ≤ k`), `J_{i₁+2}` is complete,
`i₁ = (k - 2 - j)/2`. -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) {j : ℕ} (hj3 : 3 ≤ j) (hjo : j % 2 = 1)
    {i₀ : ℕ} (hi : j ≤ 2 * i₀ + 1) (hroom : j + 2 * i₀ + 2 ≤ k) (H : HoldsArc k j i₀ (by omega)) :
    JJ k j ((k - 2 - j) / 2 + 2) = ⊤ := by
  have chain : ∀ t, i₀ + t ≤ (k - 2 - j) / 2 → HoldsArc k j (i₀ + t) (by omega) := by
    intro t
    induction t with
    | zero => intro _; exact H
    | succ t ih =>
      intro ht
      exact stepA hk5 hj3 hjo (i := i₀ + t) (by omega) (by omega) (ih (by omega))
  have h := chain ((k - 2 - j) / 2 - i₀) (by omega)
  rw [show i₀ + ((k - 2 - j) / 2 - i₀) = (k - 2 - j) / 2 by omega] at h
  have hl := stepA_last hk5 hj3 hjo (by omega) (by omega) h
  exact stepL hk5 hjo (by omega) hl
