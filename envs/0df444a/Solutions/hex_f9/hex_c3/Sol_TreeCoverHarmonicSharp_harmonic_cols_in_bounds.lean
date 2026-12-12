-- Prove2me | solution 1 for TreeCoverHarmonicSharp.harmonic_cols_in_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:05:34.069675+00:00
-- url     : https://prove2.me/submissions/4a86a5b4-cf3d-45ee-971c-35eb0919b001

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (L j i off : Nat)
    (_hj : 1 ≤ j) (hi : i < L / j) (hoff : off < j) :
    i * j + off < L := by
  have h1 : (i + 1) * j ≤ (L / j) * j := Nat.mul_le_mul_right j hi
  have h2 : (L / j) * j ≤ L := by
    have hdiv := Nat.div_add_mod L j
    rw [Nat.mul_comm] at hdiv
    omega
  have h3 : (i + 1) * j = i * j + j := by rw [Nat.add_mul, Nat.one_mul]
  omega
