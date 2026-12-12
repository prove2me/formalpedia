-- Prove2me | solution 2 for WoodallGCD.inactive_corner_t_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:54:33.904432+00:00
-- url     : https://prove2.me/submissions/8941a252-4c50-4555-81b5-276a6621d376

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ q β : Nat) (hτ : τ ≥ 3) (hβ : β < τ)
    (m' F G t : Int)
    (hG : G = F + (q : Int))
    (hF : F ≥ m' - 1)
    (hdec : G = (m' - 1) + (β : Int) + (τ : Int) * t) :
    t ≥ 0 := by
  have hq : (0:Int) ≤ q := Int.natCast_nonneg _
  have hb : (β:Int) < τ := by exact_mod_cast hβ
  have h : (τ:Int) * t > -(τ:Int) := by omega
  by_cases ht : t ≥ 0
  · exact ht
  · have : t ≤ -1 := by omega
    have : (τ:Int) * t ≤ (τ:Int) * (-1) := Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
