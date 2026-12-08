-- Prove2me | Theorems.hex_33.hex_0c.Thm_Noba2018_Periodic_candidateFromSmoothFitShape
-- name    : Noba2018.Periodic.candidateFromSmoothFitShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:03.797162+00:00
-- url     : https://prove2.me/theorems/330c9a90-8b3f-571a-9bcb-e37383f8a0af
-- title:
--   Barrier selection from a single derivative sign change
-- statement:
--   A continuous function decreasing strictly before a threshold and increasing to zero afterwards has a greatest nonnegative crossing below the threshold when it takes a positive value. If it never takes positive values, the candidate barrier is zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.candidateFromSmoothFitShape (h : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hC : ContinuousOn h (Ioi 0))
    (hleft : ∀ x, 0 < x → x < c → deriv h x < 0)
    (hright : ∀ x > c, 0 < deriv h x)
    (hlim : Tendsto h atTop (𝓝 0)) :
    let b := sSup (insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h x})
    0 ≤ b ∧ b ≤ c ∧
    ((∃ x > 0, 0 < h x) →
      0 < b ∧ b < c ∧ h b = 0 ∧ ∀ y > 0, (0 ≤ h y ↔ y ≤ b)) ∧
    ((¬ ∃ x > 0, 0 < h x) → b = 0 ∧ ∀ y > 0, h y ≤ 0) := by sorry
