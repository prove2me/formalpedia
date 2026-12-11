-- Prove2me | solution 1 for QuantumSynapticPlasticity.T19_no_hopf_trace_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:50:55.420239+00:00
-- url     : https://prove2.me/submissions/af4a5b14-00f8-4da2-a890-2f8ed30701aa

import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int

open QuantumSynapticPlasticity

theorem solution (a z gp : Int) (ha : 0 < a) (hz : 0 < z) (hgp : 0 < gp) :
    -(3 * a * z + gp) < 0 := by
  have h1 : 0 < 3 * a * z := mul_pos_int (by omega) hz
  omega
