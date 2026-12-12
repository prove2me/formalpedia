-- Prove2me | solution 1 for WoodallGCD.singleton_chain_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:51:00.734793+00:00
-- url     : https://prove2.me/submissions/60626fb7-22c9-4df3-bc9a-88b648598537

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem a1 (τ i0 j : Nat) (hi0 : i0 < τ) (_hj : j < τ) (hne : j ≠ i0) :
    (if i0 > j then (τ : Int) else 0) + (j : Int) - (i0 : Int) ≥ 1 := by
  by_cases h : i0 > j
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem a2 (phi : Int) (h : 2 * phi ≥ -1) : phi ≥ 0 := by omega
theorem a3 (phi : Int) (h : 3 * phi ≥ -1) : phi ≥ 0 := by omega

theorem shift_aux (k : Nat) (g : Nat → Int) :
    sumFin (k+1) g = g 0 + sumFin k (fun i => g (i+1)) := by
  induction k with
  | zero => simp [sumFin]
  | succ m ih =>
    show sumFin (m+1) g + g (m+1) = g 0 + (sumFin m (fun i => g (i+1)) + g (m+1))
    rw [ih]; omega

theorem a4 (τ : Nat) (hτ : τ ≥ 1) (t : Nat → Int) (k : Nat) (hk : k < τ) :
    sumFin (k + 1) (fun i => t ((i + τ - 1) % τ)) = t (τ - 1) + sumFin k t := by
  have h1 : ∀ i, i + 1 ≤ τ → i ≥ 1 → (i + τ - 1) % τ = i - 1 := by
    intro i hi h1
    have : i + τ - 1 = (i - 1) + τ := by omega
    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  have h0 : (0 + τ - 1) % τ = τ - 1 := by
    have : 0 + τ - 1 = τ - 1 := by omega
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  rw [shift_aux, h0]
  have key : ∀ m, m ≤ k → sumFin m (fun i => t ((i + 1 + τ - 1) % τ)) = sumFin m t := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      show sumFin m _ + _ = sumFin m t + t m
      rw [ih (by omega)]
      show sumFin m t + t ((m + 1 + τ - 1) % τ) = _
      have : (m + 1 + τ - 1) % τ = m := by
        have e : m + 1 + τ - 1 = m + τ := by omega
        rw [e, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      rw [this]
  rw [key k (Nat.le_refl _)]

theorem pre (τ ρ k : Nat) :
    sumNat k (sturmD τ ρ) = k * ((ρ - 1) / τ) + (k * (ρ - ((ρ - 1) / τ) * τ)) / τ := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    show sumNat k (sturmD τ ρ) + sturmD τ ρ k = _
    rw [ih]
    simp only [sturmD]
    generalize (ρ - 1) / τ = q
    generalize ρ - q * τ = r
    have hle : (k * r) / τ ≤ ((k+1) * r) / τ := Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have e : (k+1) * q = k * q + q := by rw [Nat.succ_mul]
    rw [e]
    have : (k + 1) * r = k * r + r := by rw [Nat.succ_mul]
    omega

theorem rfacts (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    ∃ q r, q = (ρ - 1) / τ ∧ r = ρ - q * τ ∧ 1 ≤ r ∧ r ≤ τ ∧ ρ = q * τ + r := by
  have h1 := Nat.div_add_mod (ρ - 1) τ
  have h2 := Nat.mod_lt (ρ - 1) (show τ > 0 by omega)
  refine ⟨(ρ - 1) / τ, ρ - (ρ - 1) / τ * τ, rfl, rfl, ?_⟩
  rw [Nat.mul_comm] at h1
  omega

theorem idn (s u : Nat) : (s+u)*(s+1) = u + (s+u+1)*s := by
  induction u with
  | zero => simp [Nat.mul_comm]
  | succ u ih =>
    have e1 : (s+(u+1))*(s+1) = (s+u)*(s+1) + (s+1) := by
      rw [← Nat.add_assoc, Nat.succ_mul]
    have e2 : (s+(u+1)+1)*s = (s+u+1)*s + s := by
      rw [show s+(u+1)+1 = (s+u+1)+1 by omega, Nat.succ_mul]
    rw [e1, e2, ih]; omega

theorem lastq (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    sturmD τ ρ (τ - 1) = (ρ - 1) / τ + 1 := by
  obtain ⟨q, r, hq, hr, h1, h2, h3⟩ := rfacts τ ρ hτ hρ
  simp only [sturmD]
  rw [← hq, ← hr]
  have e1 : (τ - 1 + 1) = τ := by omega
  rw [e1]
  have e2 : τ * r / τ = r := Nat.mul_div_cancel_left r (by omega)
  have e3 : (τ - 1) * r / τ = r - 1 := by
    obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have : (t + 1 - 1) * (s + 1) = (t - s) + (t + 1) * s := by
      have : t + 1 - 1 = t := by omega
      rw [this]
      obtain ⟨u, rfl⟩ : ∃ u, t = s + u := ⟨t - s, by omega⟩
      simp only [Nat.add_sub_cancel_left]
      exact idn s u
    rw [this, Nat.add_mul_div_left _ _ (by omega : t + 1 > 0)]
    rw [Nat.div_eq_of_lt (by omega)]
    omega
  rw [e2, e3]; omega

theorem topfit (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    ρ ≤ τ * sturmD τ ρ (τ - 1) := by
  rw [lastq τ ρ hτ hρ]
  obtain ⟨q, r, hq, hr, h1, h2, h3⟩ := rfacts τ ρ hτ hρ
  rw [← hq, Nat.mul_add, Nat.mul_one, Nat.mul_comm τ q]
  omega

theorem sumrho (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    sumNat τ (sturmD τ ρ) = ρ := by
  rw [pre]
  obtain ⟨q, r, hq, hr, h1, h2, h3⟩ := rfacts τ ρ hτ hρ
  rw [← hq, ← hr, Nat.mul_div_cancel_left r (by omega : τ > 0), Nat.mul_comm τ q]
  omega

theorem solution (τ i0 j : Nat) (hi0 : i0 < τ) (_hj : j < τ) (hne : j ≠ i0) :
    (if i0 > j then (τ : Int) else 0) + (j : Int) - (i0 : Int) ≥ 1 := a1 τ i0 j hi0 _hj hne
