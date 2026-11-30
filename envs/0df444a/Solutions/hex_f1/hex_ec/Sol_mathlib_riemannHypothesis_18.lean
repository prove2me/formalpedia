-- Prove2me | solution 18 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:08.705478+00:00
-- url     : https://prove2.me/submissions/190ede8e-a8f7-4cbb-bc69-7bfe2f68e4c1

import Mathlib
import Theorems.hex_6d.hex_63.Thm_MasulloRH_narrow_window_omitted_zero_sum
import Theorems.hex_af.hex_c8.Thm_MasulloRH_omitted_zero_cancellation_iff_RH

theorem solution : RiemannHypothesis :=
  MasulloRH.omitted_zero_cancellation_iff_RH.mp
    (fun α hα hsmall φ hφ =>
      MasulloRH.narrow_window_omitted_zero_sum α hα hsmall φ hφ)
