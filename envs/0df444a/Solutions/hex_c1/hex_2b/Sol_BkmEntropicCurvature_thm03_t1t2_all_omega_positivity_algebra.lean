-- Prove2me | solution 1 for BkmEntropicCurvature.thm03_t1t2_all_omega_positivity_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:17:59.162556+00:00
-- url     : https://prove2.me/submissions/43e88d9d-b08c-47c5-a5b6-a417db211496

theorem solution (g d w : Int)
    (hd : d > 0) (hw : w > 0) (hbound : 2 * (d * (d + w)) < g * g) :
    (g * g - d * d > d * w) /\
    (2 * (d * d * (g * g - d * d) + d * d * w * w) < g * g * (g * g - d * d)) := by
  have hdw : d * w > 0 := Int.mul_pos hd hw
  have hd2 : d * d > 0 := Int.mul_pos hd hd
  have h1 : g * g - d * d > d * w := by
    have hexp : 2 * (d * (d + w)) = 2 * (d * d) + 2 * (d * w) := by grind
    omega
  have hdiff : (g * g - d * d) - d * w > 0 := by omega
  have hmul : d * w * ((g * g - d * d) - d * w) > 0 := Int.mul_pos hdw hdiff
  have hdw_lt : d * d * w * w < d * w * (g * g - d * d) := by
    have hre : d * w * ((g * g - d * d) - d * w) = d * w * (g * g - d * d) - d * d * w * w := by grind
    omega
  have hsum : d * d * (g * g - d * d) + d * d * w * w < d * (d + w) * (g * g - d * d) := by
    have hre : d * d * (g * g - d * d) + d * w * (g * g - d * d) = d * (d + w) * (g * g - d * d) := by grind
    omega
  have hpos_gd : g * g - d * d > 0 := by omega
  have hgap : g * g - 2 * (d * (d + w)) > 0 := by omega
  have hprod : (g * g - 2 * (d * (d + w))) * (g * g - d * d) > 0 := Int.mul_pos hgap hpos_gd
  have h2 : 2 * (d * d * (g * g - d * d) + d * d * w * w) < g * g * (g * g - d * d) := by
    have hre : (g * g - 2 * (d * (d + w))) * (g * g - d * d)
        = g * g * (g * g - d * d) - 2 * (d * (d + w) * (g * g - d * d)) := by grind
    omega
  exact ⟨h1, h2⟩
