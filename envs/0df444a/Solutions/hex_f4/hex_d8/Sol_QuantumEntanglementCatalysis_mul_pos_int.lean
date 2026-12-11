-- Prove2me | solution 1 for QuantumEntanglementCatalysis.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:29:24.948788+00:00
-- url     : https://prove2.me/submissions/5ad8792c-eddb-472f-96bb-888fb6485bb8

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
