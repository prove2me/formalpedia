-- Prove2me | solution 23 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:33:26.324011+00:00
-- url     : https://prove2.me/submissions/aa637f0a-b28c-4761-aa84-c7306cc82326

import Mathlib
import Theorems.hex_91.hex_a0.Thm_Riemann_hypothesis__91a068
import Theorems.hex_7a.hex_32.Thm_riemannHypothesis_iff_zeros_in_strip_on_line

theorem solution : RiemannHypothesis :=
  riemannHypothesis_iff_zeros_in_strip_on_line.mpr (fun s hz h0 h1 => Riemann_hypothesis s h0 h1 hz)
