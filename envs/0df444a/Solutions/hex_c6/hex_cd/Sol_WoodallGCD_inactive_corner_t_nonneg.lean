-- Prove2me | solution 1 for WoodallGCD.inactive_corner_t_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:54:17.384861+00:00
-- url     : https://prove2.me/submissions/5f7a4808-b80b-431c-b6e4-1b9365b440f5

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ q β : Nat) (hτ : τ ≥ 3) (hβ : β < τ)
    (m' F G t : Int)
    (hG : G = F + (q : Int))
    (hF : F ≥ m' - 1)
    (hdec : G = (m' - 1) + (β : Int) + (τ : Int) * t) :
    t ≥ 0 := by
  have h1 : (τ : Int) * t ≥ -((β : Int)) := by omega
  by_cases ht : t ≥ 0
  · exact ht
  · have hle : t ≤ -1 := by omega
    have hmul : (τ : Int) * t ≤ (τ : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
    omega
