-- Prove2me | solution 1 for IlanSharonWolfson2026.lemma303
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:16:57.288281+00:00
-- url     : https://prove2.me/submissions/ce1d9f7c-d7af-43a1-9f61-b6d07d300f1e

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem lemma303' {K : ℕ} (hK : 1 ≤ K) (g : ℕ) (m : ℤ) :
    (K : ℤ) ∣ (g : ℤ) * m ↔ (d0 K g : ℤ) ∣ m := by
  unfold d0
  have hd : 0 < Nat.gcd K g := Nat.gcd_pos_of_pos_left g (by omega)
  obtain ⟨K', hK'⟩ := Nat.gcd_dvd_left K g
  obtain ⟨g', hg'⟩ := Nat.gcd_dvd_right K g
  have hcop : Nat.Coprime (K / Nat.gcd K g) (g / Nat.gcd K g) := Nat.coprime_div_gcd_div_gcd hd
  have e1 : K / Nat.gcd K g = K' := Nat.div_eq_of_eq_mul_right hd hK'
  have e2 : g / Nat.gcd K g = g' := Nat.div_eq_of_eq_mul_right hd hg'
  rw [e1, e2] at hcop
  rw [e1]
  have hd0 : ((Nat.gcd K g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hKc : (K : ℤ) = (Nat.gcd K g : ℤ) * (K' : ℤ) := by exact_mod_cast hK'
  have hgc : (g : ℤ) = (Nat.gcd K g : ℤ) * (g' : ℤ) := by exact_mod_cast hg'
  rw [hKc, hgc, mul_assoc, mul_dvd_mul_iff_left hd0]
  have hco : IsCoprime (K' : ℤ) (g' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  constructor
  · intro h
    exact hco.dvd_of_dvd_mul_left h
  · intro h
    exact Dvd.dvd.mul_left h _

end IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem solution {K : ℕ} (hK : 1 ≤ K) (g : ℕ) (m : ℤ) :
    (K : ℤ) ∣ (g : ℤ) * m ↔ (d0 K g : ℤ) ∣ m :=
  Dev.lemma303' hK g m
