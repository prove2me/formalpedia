-- Prove2me | solution 1 for NonlinearChoiDegreeD.zero_sum_border_am_gm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:17:07.419787+00:00
-- url     : https://prove2.me/submissions/2795fd47-aa64-4dfe-ac74-9e4f1118e8bf

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (s1 s2 t : Int) :
    4 * (s1 * s2 - t * t) ≤ (s1 + s2) * (s1 + s2) := by
  have h1 : 0 ≤ (s1 - s2) * (s1 - s2) := by
    by_cases h : 0 ≤ s1 - s2
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -(s1 - s2) := by omega
      have hm : 0 ≤ (-(s1 - s2)) * (-(s1 - s2)) := Int.mul_nonneg h' h'
      grind
  have h2 : 0 ≤ t * t := by
    by_cases h : 0 ≤ t
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -t := by omega
      have hm : 0 ≤ (-t) * (-t) := Int.mul_nonneg h' h'
      grind
  grind
