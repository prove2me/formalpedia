-- Prove2me | solution 1 for GlobalTheory.LevelTr.ennreal_volume_ratio_step_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:58:02.157868+00:00
-- url     : https://prove2.me/submissions/c6f0cd68-1b47-42e8-9337-a53ba459495c

import Mathlib
open scoped Matrix
open NumberField

theorem solution {R : Type} [CommRing R] (a b c k t : R) (h : a * k = 1) :
    a * (b * (c * k * t)) = c * b * t := by
  linear_combination (b * c * t) * h
