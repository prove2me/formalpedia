-- Prove2me | solution 1 for UnionClosedWojcik.ltop_chord_domination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:11:16.425317+00:00
-- url     : https://prove2.me/submissions/f934036f-f84d-4496-acdc-69ea552fdc55

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_16.hex_85.Thm_UnionClosedWojcik_binary_chord_bound
import Theorems.hex_3e.hex_79.Thm_UnionClosedWojcik_sBin_add_pow2
import Theorems.hex_5d.hex_fc.Thm_UnionClosedWojcik_sBin_pow2

open UnionClosedWojcik in
theorem solution (r t k : Nat) (ht : 1 ≤ t) (hk : k + 2 ≤ 2 ^ t) :
    2 * r + t * 2 ^ t + (t + 2) * k + 2 * sBin (2 ^ t + k + 1) ≤
      2 * (r + t * (2 ^ t + k) + 2 * k + 1) := by
  have hsum : 2 ^ t + k + 1 = 2 ^ t + (k + 1) := by omega
  rw [hsum, sBin_add_pow2 t (k + 1) (by omega)]
  have hs2 := sBin_pow2 t
  have hch := binary_chord_bound t ht k hk
  have hexp : t * (2 ^ t + k) = t * 2 ^ t + t * k := Nat.mul_add t (2 ^ t) k
  have hexp2 : (t + 2) * k = t * k + 2 * k := Nat.add_mul t 2 k
  omega
