-- Prove2me | solution 22 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:30:25.676636+00:00
-- url     : https://prove2.me/submissions/a3381e98-a996-4839-bf6a-7a85b700c13d

import Mathlib
import Theorems.hex_47.hex_ba.Thm_rhOfAll

theorem solution : RiemannHypothesis :=
  fun s hz htriv hone => rhOfAll s hz htriv hone
