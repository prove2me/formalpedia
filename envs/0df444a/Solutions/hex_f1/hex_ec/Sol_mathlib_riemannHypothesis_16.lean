-- Prove2me | solution 16 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:07.002118+00:00
-- url     : https://prove2.me/submissions/e36c2154-1265-4229-9f47-673128b45d7d

import Mathlib
import Theorems.hex_88.hex_a2.Thm_MasulloRH_trace_formula_rational
import Theorems.hex_fc.hex_9e.Thm_MasulloRH_trace_formula_rational_iff_RH

theorem solution : RiemannHypothesis :=
  MasulloRH.trace_formula_rational_iff_RH.mp
    (fun α hα φ hφ => MasulloRH.trace_formula_rational α hα φ hφ)
