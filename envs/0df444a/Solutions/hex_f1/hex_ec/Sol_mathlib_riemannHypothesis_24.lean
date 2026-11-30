-- Prove2me | solution 24 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:33:27.896769+00:00
-- url     : https://prove2.me/submissions/d49321b9-08c7-4808-8071-f0899c6848ce

import Mathlib
import Theorems.hex_9c.hex_30.Thm_connes_spectral_rh
import Theorems.hex_7a.hex_32.Thm_riemannHypothesis_iff_zeros_in_strip_on_line

theorem solution : RiemannHypothesis :=
  riemannHypothesis_iff_zeros_in_strip_on_line.mpr (fun s hz h0 h1 => connes_spectral_rh s h0 h1 hz)
