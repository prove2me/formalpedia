-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.unweighted_c7_bar_rigorous_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:04:06.822912+00:00
-- url     : https://prove2.me/submissions/4a8febb5-7f82-4732-8cd5-50f1ce156096

import Mathlib.Tactic.NormNum

theorem solution :
    let u_ub : Int := 18020 * 18020 + 18020 * 10000 - 2 * 10000 * 10000
    3 * u_ub ^ 2 < 2 * 14 * (10000 * 10000) ^ 2 := by
  intro u_ub
  simp only [u_ub]
  norm_num
