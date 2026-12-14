-- Prove2me | Theorems.hex_37.hex_10.Thm_BoundedPrimeGap_radial_trial_upper_50
-- name    : BoundedPrimeGap.radial_trial_upper_50
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T17:46:35.935455+00:00
-- url     : https://prove2.me/theorems/37102c3a-631e-5084-adb0-67bbbdd3ee26
-- title:
--   A strict barrier below four for continuous radial trials on the epsilon-enlarged 50-simplex
-- statement:
--   For any continuous real profile g, truncate g of the slack to the nonnegative 50-simplex of radius 26/25. The sum of the squared half-line marginals, each integrated over the projected 49-simplex of radius 24/25, is at most 192/49 times the square integral of the trial. Thus every such trial with positive square integral has ratio strictly less than four.
-- source:
--   Weighted square-completion estimate for the variational problem of D. H. J. Polymath, arXiv:1407.4897v4, Theorem 3.12 and Section 6 (coordinate-sum trials); https://arxiv.org/html/1407.4897v4#S6 .

import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

open MeasureTheory Set BoundedPrimeGap

theorem BoundedPrimeGap.radial_trial_upper_50 :
    ∀ g : ℝ → ℝ, Continuous g →
      let F := (simplex (26/25) 50).indicator
        (fun t : Fin 50 → ℝ => g (26/25 - ∑ j, t j))
      (∑ i : Fin 50, ∫ y in simplex (24/25) 49,
        (∫ s in Ici (0:ℝ), F (i.insertNth (α := fun _ => ℝ) s y))^2)
        ≤ (192/49 : ℝ) * integralI F := by
  sorry
