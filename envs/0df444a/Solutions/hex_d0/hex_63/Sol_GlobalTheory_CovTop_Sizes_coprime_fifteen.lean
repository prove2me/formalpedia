-- Prove2me | solution 1 for GlobalTheory.CovTop.Sizes.coprime_fifteen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:55:20.078921+00:00
-- url     : https://prove2.me/submissions/e96a2d96-e3cf-4f18-a38c-65e82778c07c

import Mathlib

theorem solution {g : ℕ} (hg : g.Prime) (h : 15 < g) : Nat.Coprime 15 g := by
  have : Nat.Coprime g 15 := by
    rw [Nat.Prime.coprime_iff_not_dvd hg]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  exact this.symm
