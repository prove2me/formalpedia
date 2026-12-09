-- Prove2me | solution 1 for FrontierF132.unified_minor_bezout_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:58:24.424533+00:00
-- url     : https://prove2.me/submissions/6b55d570-565a-46e5-8a48-67971f609a7f

theorem solution (u v q mu P : Int) (h : u * q + v * mu = 1) :
    (u * q) * P + (v * mu) * P = P := by
  have h1 : (u * q) * P + (v * mu) * P = (u * q + v * mu) * P := by
    rw [Int.add_mul]
  rw [h1, h, Int.one_mul]
