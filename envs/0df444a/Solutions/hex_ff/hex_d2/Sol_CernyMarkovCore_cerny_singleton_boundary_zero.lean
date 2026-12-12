-- Prove2me | solution 1 for CernyMarkovCore.cerny_singleton_boundary_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:37:11.937131+00:00
-- url     : https://prove2.me/submissions/2ee30a40-7aab-4206-b4cd-03d83e422303

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n p Q : Int) :
    cernyWrapPsi6 0 (n - 1) p Q = cernyFullNum6 n p Q := by
  dsimp only [cernyWrapPsi6, cernyFullNum6, binom2x2]
  have h1 : 0 + (n - 1) + 1 = n := by omega
  have h2 : n * (n - 1) - 2 * (n - 1) = (n - 1) * (n - 1 - 1) := by
    calc n * (n - 1) - 2 * (n - 1)
        = (n - 2) * (n - 1) := (Int.sub_mul n 2 (n - 1)).symm
      _ = (n - 1) * (n - 2) := Int.mul_comm _ _
      _ = (n - 1) * (n - 1 - 1) := by
          have : n - 2 = n - 1 - 1 := by omega
          rw [this]
  rw [h1, h2]
