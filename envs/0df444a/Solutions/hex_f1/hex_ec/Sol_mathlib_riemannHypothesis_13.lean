-- Prove2me | solution 13 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:04.180811+00:00
-- url     : https://prove2.me/submissions/32d2a092-0265-4449-9127-91c85f95b8c3

import Mathlib
import Theorems.hex_3f.hex_16.Thm_moebius_dirichlet_series_holomorphic_extension
import Theorems.hex_ea.hex_60.Thm_riemann_hypothesis_iff_moebius_holomorphic_extension

theorem solution : RiemannHypothesis :=
  riemann_hypothesis_iff_moebius_holomorphic_extension.mpr
    moebius_dirichlet_series_holomorphic_extension
