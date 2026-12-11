-- Prove2me | solution 1 for GKSLClosureThermalRicci.qubit_gad_trace_sym_and_det_crossing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:02:33.72906+00:00
-- url     : https://prove2.me/submissions/f16cb3d3-f086-406d-bc1b-3a5972f28eb0

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (p q g : Int) :
    let tr_num (a b : Int) := 2 * g * (3 * (a + b) - 2 * a) + (8 * g * g + 4 * g * a + a * b)
    let det_num (a b : Int) :=
      (3 * (a + b) - 2 * a) * (8 * g * g + 4 * g * a + a * b) - 2 * a * b * b
    (tr_num p q = tr_num q p) ∧
    (det_num p q - det_num q p = 4 * g * (p - q) * ((p + q) - 4 * g)) := by
  refine ⟨by grind, by grind⟩
