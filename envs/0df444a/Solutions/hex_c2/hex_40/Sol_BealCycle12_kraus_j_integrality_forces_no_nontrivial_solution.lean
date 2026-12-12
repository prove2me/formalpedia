-- Prove2me | solution 1 for BealCycle12.kraus_j_integrality_forces_no_nontrivial_solution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:48:16.383308+00:00
-- url     : https://prove2.me/submissions/be3d4704-141b-42fd-bf9b-e1b4e45b5ae0

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem solution
    (a b c : Int) (p : Nat) (hp : p >= 3)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : a ^ 3 + b ^ 3 = c ^ p)
    (hcop : Nat.Coprime (6912 * a.natAbs ^ 3 * b.natAbs ^ 3) (c.natAbs ^ (2 * p)))
    (hint : c.natAbs ^ (2 * p) ∣ 6912 * a.natAbs ^ 3 * b.natAbs ^ 3) :
    False := by
  have hc1 : c.natAbs ^ (2 * p) = 1 := by
    have hd1 : c.natAbs ^ (2 * p) ∣ 1 := by
      have hg := hcop.gcd_eq_one
      have hdiv := Nat.dvd_gcd hint (Nat.dvd_refl (c.natAbs ^ (2 * p)))
      rw [hg] at hdiv
      exact hdiv
    exact Nat.eq_one_of_dvd_one hd1
  have hcabs : c.natAbs = 1 := by
    if hc0 : c.natAbs = 0 then
      rw [hc0, Nat.zero_pow (by omega)] at hc1
      omega
    else if hc2 : c.natAbs ≥ 2 then
      have hge2 : c.natAbs ^ (2 * p) ≥ 2 ^ (2 * p) := Nat.pow_le_pow_left hc2 (2 * p)
      have h2ge2 : 2 ^ (2 * p) ≥ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 ^ 6 = 64 := by decide
      omega
    else
      omega
  have hcp_abs : (c ^ p).natAbs = 1 := by
    rw [Int.natAbs_pow, hcabs, Nat.one_pow]
  have hab_pm1 : a ^ 3 + b ^ 3 = 1 ∨ a ^ 3 + b ^ 3 = -1 := by
    rw [heq]
    cases h : c ^ p with
    | ofNat m =>
      rw [h] at hcp_abs
      have hm : m = 1 := hcp_abs
      subst hm; left; rfl
    | negSucc m =>
      rw [h] at hcp_abs
      have hm : m + 1 = 1 := hcp_abs
      have hm0 : m = 0 := by omega
      subst hm0; right; rfl
  have hcube_step : ∀ v : Nat, v ≥ 1 → (v + 1) ^ 3 ≥ v ^ 3 + 7 := by
    intro v hv
    have hsq : (v + 1) * (v + 1) = v * v + 2 * v + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hexp : (v + 1) ^ 3 = v * v * v + 3 * (v * v) + 3 * v + 1 := by
      have h1 : (v + 1) ^ 3 = (v + 1) * (v + 1) * (v + 1) := by simp [Nat.pow_succ]
      rw [h1, hsq, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h2v : 2 * v * v = 2 * (v * v) := Nat.mul_assoc 2 v v
      rw [h2v]
      omega
    have hv3 : v ^ 3 = v * v * v := by simp [Nat.pow_succ]
    have hv2 : v * v ≥ 1 := Nat.mul_le_mul hv hv
    omega
  have hcube_gap : ∀ u v : Nat, u ≥ 1 → v ≥ 1 → u ^ 3 + v ^ 3 ≠ 1 ∧ (u ^ 3 ≥ v ^ 3 → u ^ 3 - v ^ 3 ≠ 1) := by
    intro u v hu hv
    constructor
    · have hu1 : u ^ 3 ≥ 1 := Nat.one_le_pow 3 u (by omega)
      have hv1 : v ^ 3 ≥ 1 := Nat.one_le_pow 3 v (by omega)
      omega
    · intro hge
      if heqv : u = v then
        subst heqv; omega
      else if hlt : u < v then
        have hstep : u + 1 ≤ v := hlt
        have h1 : (u + 1) ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left hstep 3
        have h2 : (u + 1) ^ 3 ≥ u ^ 3 + 7 := hcube_step u hu
        omega
      else
        have hgt : v + 1 ≤ u := by omega
        have h1 : (v + 1) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hgt 3
        have h2 : (v + 1) ^ 3 ≥ v ^ 3 + 7 := hcube_step v hv
        omega
  have ha1 : a.natAbs ≥ 1 := by omega
  have hb1 : b.natAbs ≥ 1 := by omega
  have hga := hcube_gap a.natAbs b.natAbs ha1 hb1
  have hgb := hcube_gap b.natAbs a.natAbs hb1 ha1
  have hcube_sign : ∀ w : Int, (w ≥ 0 → w ^ 3 = (w.natAbs ^ 3 : Nat)) ∧ (w < 0 → w ^ 3 = -((w.natAbs ^ 3 : Nat) : Int)) := by
    intro w
    constructor
    · intro hw
      have hw' : w = (w.natAbs : Int) := by omega
      rw [hw']; simp [Int.natCast_pow]
    · intro hw
      have hw' : w = -((w.natAbs : Int)) := by omega
      rw [hw', Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      simp [Int.mul_neg, Int.neg_mul, Int.natCast_pow, Int.pow_succ]
  if hsa : a ≥ 0 then
    if hsb : b ≥ 0 then
      have ha3 := (hcube_sign a).1 hsa
      have hb3 := (hcube_sign b).1 hsb
      rw [ha3, hb3] at hab_pm1
      rcases hab_pm1 with h1 | h2
      · exact hga.1 (by omega)
      · omega
    else
      have ha3 := (hcube_sign a).1 hsa
      have hb3 := (hcube_sign b).2 (by omega)
      rw [ha3, hb3] at hab_pm1
      rcases hab_pm1 with h1 | h2
      · exact hga.2 (by omega) (by omega)
      · exact hgb.2 (by omega) (by omega)
  else
    if hsb : b ≥ 0 then
      have ha3 := (hcube_sign a).2 (by omega)
      have hb3 := (hcube_sign b).1 hsb
      rw [ha3, hb3] at hab_pm1
      rcases hab_pm1 with h1 | h2
      · exact hgb.2 (by omega) (by omega)
      · exact hga.2 (by omega) (by omega)
    else
      have ha3 := (hcube_sign a).2 (by omega)
      have hb3 := (hcube_sign b).2 (by omega)
      rw [ha3, hb3] at hab_pm1
      rcases hab_pm1 with h1 | h2
      · omega
      · exact hga.1 (by omega)
