-- Prove2me | solution 2 for QuantumImmunology.T33_mimicry_peak_autoimmunity_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:00:20.632059+00:00
-- url     : https://prove2.me/submissions/f743e49e-d08c-4aab-8b0c-bb6765a50898

import Theorems.hex_da.hex_00.Thm_QuantumImmunology_sq_pos_of_ne_zero

open QuantumImmunology

theorem solution (r S : Int) (hr : 0 < r) (_hlt : r < S) :
    S * S - r * r < S * S := by
  have hpos := sq_pos_of_ne_zero r (by omega)
  omega
