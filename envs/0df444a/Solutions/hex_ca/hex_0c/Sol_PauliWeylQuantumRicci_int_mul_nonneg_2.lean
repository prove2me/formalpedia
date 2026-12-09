-- Prove2me | solution 2 for PauliWeylQuantumRicci.int_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:50:45.715458+00:00
-- url     : https://prove2.me/submissions/beafffe6-3abf-4998-9996-7a3ebc2c7833

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
