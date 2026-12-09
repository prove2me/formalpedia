-- Prove2me | solution 1 for QDeformedDiscreteRicci.int_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:07:48.873935+00:00
-- url     : https://prove2.me/submissions/2a87673f-d36f-4302-aab2-0b4c5a2c9d0d

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
