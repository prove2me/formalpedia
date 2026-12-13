-- Prove2me | Theorems.hex_42.hex_dd.Thm_HlibiciucLeahu2026_eqn_2_1_2_2
-- name    : HlibiciucLeahu2026.eqn_2_1_2_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:26.8965+00:00
-- url     : https://prove2.me/theorems/42dd0452-8389-532e-9dd2-6b0f678473b2
-- title:
--   (2.1), (2.2): the min-max cdf K from the joint cdf H
-- statement:
--   K(w, z) = K(z, z) for z < w, and K(w, z) = H(w, z) + H(z, w) - H(w, w) for w ≤ z.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Eqs. (2.1), (2.2)

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem eqn_2_1_2_2 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    (∀ w z : ℝ, z < w → minMaxCdf μ w z = minMaxCdf μ z z) ∧
    (∀ w z : ℝ, w ≤ z →
      minMaxCdf μ w z = jointCdf μ w z + jointCdf μ z w - jointCdf μ w w) := by
  sorry

end HlibiciucLeahu2026
