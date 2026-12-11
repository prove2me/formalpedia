-- Prove2me | solution 1 for QuantumSynapticPlasticity.mul_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:47:17.180338+00:00
-- url     : https://prove2.me/submissions/29a49c3f-340e-427f-873a-8e025c9016fa

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
