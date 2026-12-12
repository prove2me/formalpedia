-- Prove2me | solution 1 for WoodallGCD.sturmian_m0_cut_subcase2a
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:51:40.780627+00:00
-- url     : https://prove2.me/submissions/b2ace91b-6eca-4cce-9a2d-db8c59332862

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_c4.hex_c6.Thm_WoodallGCD_sturmian_last_eq_q_plus_1

open WoodallGCD

theorem solution (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    sturmM0 τ ρ = 1 + (ρ - sturmD τ ρ (τ - 1)) := by
  rw [sturmian_last_eq_q_plus_1 τ ρ hτ hρ]
  unfold sturmM0
  have hq : (ρ - 1) / τ ≤ ρ - 1 := Nat.div_le_self (ρ - 1) τ
  omega
