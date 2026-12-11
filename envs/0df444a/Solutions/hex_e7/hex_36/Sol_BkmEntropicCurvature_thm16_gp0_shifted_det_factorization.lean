-- Prove2me | solution 1 for BkmEntropicCurvature.thm16_gp0_shifted_det_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:20:59.757438+00:00
-- url     : https://prove2.me/submissions/84fd8177-8e82-4c74-9af8-a6776a6ac2a9

theorem solution (h Om rm : Int) :
    let s2 := h * h + 4 * Om * Om
    let d1 := 2 * h * (2 * Om * Om + h * h) - h * s2
    let d2 := h * (8 * Om * Om + h * h) - h * s2
    let off2 := (-8 * Om * Om * Om) * rm * rm + 4 * Om * (2 * Om * Om + h * h)
    4 * rm * rm * d1 * d2 - off2 * off2
    = 16 * Om * Om * (rm - 1) * (rm + 1)
      * (h * h + 2 * Om * Om - 2 * Om * Om * rm)
      * (h * h + 2 * Om * Om + 2 * Om * Om * rm) := by
  grind
