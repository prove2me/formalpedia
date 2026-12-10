-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm13_strict_convex_unique_critical
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:35:24.688975+00:00
-- url     : https://prove2.me/submissions/71a6a46c-c41b-4063-b9d7-3a868eaf2ded

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution {α : Type} (dotDiff : α → α → Int)
    (u v : α) (hzero : dotDiff u v = 0)
    (hstrict : u ≠ v → 0 < dotDiff u v) (hdec : Decidable (u = v)) : u = v := by
  cases hdec with
  | isTrue h => exact h
  | isFalse hne =>
    have hpos := hstrict hne
    rw [hzero] at hpos
    exact absurd hpos (Int.lt_irrefl 0)
