-- Prove2me | solution 1 for QuantumAllostery.mul_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:13:02.213631+00:00
-- url     : https://prove2.me/submissions/0ff9b5ca-fceb-4156-bba0-5c870918d436

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
