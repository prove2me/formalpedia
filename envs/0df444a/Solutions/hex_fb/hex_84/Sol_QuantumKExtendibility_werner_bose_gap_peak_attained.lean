-- Prove2me | solution 1 for QuantumKExtendibility.werner_bose_gap_peak_attained
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:34:55.882584+00:00
-- url     : https://prove2.me/submissions/3c6e86ba-88f3-4207-988a-a7ddff1ea753

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (d : Nat) (hd : 3 ≤ d) :
    (d - 1) * (Nat.min (d - 1) (d - 1) - 1) = (d - 1) * (d - 2) := by
  have h1 : Nat.min (d - 1) (d - 1) = d - 1 := Nat.min_self _
  have h2 : d - 1 - 1 = d - 2 := by omega
  rw [h1, h2]
