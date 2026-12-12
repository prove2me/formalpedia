-- Prove2me | solution 1 for WoodallGCD.sturmian_last_eq_q_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:50:56.192167+00:00
-- url     : https://prove2.me/submissions/dd2c9054-8927-4928-a078-fbd17b423a99

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    sturmD τ ρ (τ - 1) = (ρ - 1) / τ + 1 := by
  unfold sturmD
  dsimp only
  have hqle : ((ρ - 1) / τ) * τ ≤ ρ - 1 := Nat.div_mul_le_self (ρ - 1) τ
  have hr1 : ρ - ((ρ - 1) / τ) * τ ≥ 1 := by omega
  have hr2 : ρ - ((ρ - 1) / τ) * τ ≤ τ := by
    have hmod : (ρ - 1) % τ < τ := Nat.mod_lt (ρ - 1) (by omega)
    have hdm : τ * ((ρ - 1) / τ) + (ρ - 1) % τ = ρ - 1 := Nat.div_add_mod (ρ - 1) τ
    rw [Nat.mul_comm] at hdm
    omega
  have htop : ((τ - 1 + 1) * (ρ - ((ρ - 1) / τ) * τ)) / τ = ρ - ((ρ - 1) / τ) * τ := by
    have : τ - 1 + 1 = τ := by omega
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hprev : ((τ - 1) * (ρ - ((ρ - 1) / τ) * τ)) / τ = (ρ - ((ρ - 1) / τ) * τ) - 1 := by
    let r := ρ - ((ρ - 1) / τ) * τ
    have h1 : (τ - 1) * r = τ * (r - 1) + (τ - r) := by
      have ha : (τ - 1) * r + r = τ * r := by
        have ht : τ = (τ - 1) + 1 := by omega
        calc (τ - 1) * r + r = (τ - 1) * r + 1 * r := by rw [Nat.one_mul]
          _ = ((τ - 1) + 1) * r := (Nat.add_mul (τ - 1) 1 r).symm
          _ = τ * r := by rw [← ht]
      have hb : τ * (r - 1) + τ = τ * r := by
        have hr' : r = (r - 1) + 1 := by omega
        calc τ * (r - 1) + τ = τ * (r - 1) + τ * 1 := by rw [Nat.mul_one]
          _ = τ * ((r - 1) + 1) := (Nat.mul_add τ (r - 1) 1).symm
          _ = τ * r := by rw [← hr']
      omega
    change ((τ - 1) * r) / τ = r - 1
    rw [h1, Nat.mul_add_div (by omega)]
    have hlt : (τ - r) / τ = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rw [htop, hprev]
  rw [Nat.add_sub_assoc (show (ρ - (ρ - 1) / τ * τ) - 1 ≤ ρ - (ρ - 1) / τ * τ by omega)]
  omega
