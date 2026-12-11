-- Prove2me | solution 1 for QuantumMorphogenesis.T21_absolute_dephasing_erasure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:22:54.009488+00:00
-- url     : https://prove2.me/submissions/9929c9e6-78a4-43ca-aafb-57406b87aef5

import Theorems.hex_a0.hex_93.Thm_QuantumMorphogenesis_T20_dephasing_reactivity_shift

open QuantumMorphogenesis

theorem solution (g1 g2 a b gp : Int)
    (hcut : (g1 - g2) * (g1 - g2) + (a + b) * (a + b) ≤ (g1 + g2 + 2 * gp) * (g1 + g2 + 2 * gp)) :
    (a + b) * (a + b) ≤ 4 * ((g1 + gp) * (g2 + gp)) := by
  have hid := T20_dephasing_reactivity_shift g1 g2 a b gp
  omega
