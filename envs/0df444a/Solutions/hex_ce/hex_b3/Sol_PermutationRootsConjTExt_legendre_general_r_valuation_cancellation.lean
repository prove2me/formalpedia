-- Prove2me | solution 1 for PermutationRootsConjTExt.legendre_general_r_valuation_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:12:59.408347+00:00
-- url     : https://prove2.me/submissions/5d62b84c-544c-48d4-9ee1-a7d0b4d5659e

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1
import Theorems.hex_71.hex_f8.Thm_PermutationRootsConjTExt_geomSum_ge_succ

open PermutationRootsConjTExt

theorem solution (p v M vM vrf vTr : Nat) (hp : p ≥ 1) :
    (M * geomSum p v + vM + vrf + vTr) - (vrf + ((v + 1) * M + vM)) = vTr + M * valSlope p v := by
  have hge : geomSum p v ≥ v + 1 := geomSum_ge_succ p hp v
  have h1 : (v + 1) * M = M * (v + 1) := Nat.mul_comm (v + 1) M
  have h2 : M * geomSum p v = M * valSlope p v + M * (v + 1) := by
    unfold valSlope
    rw [← Nat.mul_add]
    have hadd : geomSum p v - (v + 1) + (v + 1) = geomSum p v := Nat.sub_add_cancel hge
    rw [hadd]
  omega
