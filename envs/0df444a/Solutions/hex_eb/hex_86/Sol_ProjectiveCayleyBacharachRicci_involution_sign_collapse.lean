-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.involution_sign_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:03:54.697767+00:00
-- url     : https://prove2.me/submissions/ffefe070-5b95-4240-9afd-5b0123ed73ab

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (ei ej yi yj : Int)
    (hei : ei = 1 ∨ ei = -1) (hej : ej = 1 ∨ ej = -1)
    (hrep : ei * ej * (yi - yj) = -(yi - yj)) (heq : ei = ej) :
    yi = yj := by
  subst heq
  rcases hei with rfl | rfl <;> omega
