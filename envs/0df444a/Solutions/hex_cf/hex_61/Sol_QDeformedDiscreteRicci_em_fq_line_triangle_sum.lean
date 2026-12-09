-- Prove2me | solution 1 for QDeformedDiscreteRicci.em_fq_line_triangle_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:13:23.551951+00:00
-- url     : https://prove2.me/submissions/97a8789a-78d5-4b0c-ba8d-06ae6c390899

theorem solution (q a1 : Int) :
    (q + 2) + (a1 - (q - 2)) = 4 + a1 := by
  omega
