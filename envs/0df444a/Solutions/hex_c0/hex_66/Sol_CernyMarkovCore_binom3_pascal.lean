-- Prove2me | solution 1 for CernyMarkovCore.binom3_pascal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:35:42.453379+00:00
-- url     : https://prove2.me/submissions/60fd3568-1e79-476b-8249-b39e8d1e3aff

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (g : Int) :
    binom3x6 (g + 1) - binom3x6 g = 3 * binom2x2 g := by
  dsimp only [binom3x6, binom2x2]
  have h1 : g + 1 - 1 = g := by omega
  have h2 : g + 1 - 2 = g - 1 := by omega
  rw [h1, h2]
  have h3 : (g + 1) * g * (g - 1) = (g + 1) * (g * (g - 1)) := Int.mul_assoc _ _ _
  have h4 : g * (g - 1) * (g - 2) = (g - 2) * (g * (g - 1)) := Int.mul_comm _ _
  rw [h3, h4, ← Int.sub_mul]
  have h5 : g + 1 - (g - 2) = 3 := by omega
  rw [h5]
