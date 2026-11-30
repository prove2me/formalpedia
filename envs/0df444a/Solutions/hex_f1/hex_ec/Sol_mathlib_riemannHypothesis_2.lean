-- Prove2me | solution 2 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:19:24.799695+00:00
-- url     : https://prove2.me/submissions/3f5f65a1-ec62-452d-85bf-82df88b8937d

import Mathlib
import Theorems.hex_05.hex_3e.Thm_riemannZeta_eq_zero_re

theorem solution : RiemannHypothesis :=
  fun s hz htriv hone => riemannZeta_eq_zero_re s hz htriv hone
