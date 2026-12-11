-- Prove2me | solution 1 for OV96.prodList_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:12:58.938438+00:00
-- url     : https://prove2.me/submissions/bdbbdf67-911c-4110-a37b-bdc9016ffdb1

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (xs : List Int) (h : allGeOne xs) : 1 ≤ prodList xs := by
  induction xs with
  | nil => simp [prodList]
  | cons x xs ih =>
    simp only [allGeOne] at h
    simp only [prodList]
    have := ih h.2
    have h1 := h.1
    calc (1:Int) = 1 * 1 := by omega
      _ ≤ x * prodList xs := Int.mul_le_mul h1 this (by omega) (by omega)
