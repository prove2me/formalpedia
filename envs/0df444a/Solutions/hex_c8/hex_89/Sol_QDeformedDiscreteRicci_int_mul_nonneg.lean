-- Prove2me | solution 1 for QDeformedDiscreteRicci.int_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:07:32.379878+00:00
-- url     : https://prove2.me/submissions/72d7f19c-eea6-4628-96fa-abd0896f7993

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
