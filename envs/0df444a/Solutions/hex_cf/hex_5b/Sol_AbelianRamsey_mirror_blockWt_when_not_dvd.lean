-- Prove2me | solution 1 for AbelianRamsey.mirror_blockWt_when_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:25:37.16899+00:00
-- url     : https://prove2.me/submissions/455b5cb1-663d-43c8-b72b-65b2d6285ccd

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
import Theorems.hex_34.hex_43.Thm_AbelianRamsey_christoffel_blockWt_bounds

open AbelianRamsey

theorem solution (h p i m : Nat) (hh : 2 ≤ h) (hp1 : 1 ≤ p)
    (hgcd : Nat.gcd p h = 1) (hndvd : m % h ≠ 0) :
    (m * p) / h ≤ blockWt (mirrorS h p) i m ∧
    blockWt (mirrorS h p) i m ≤ (m * p) / h + 1 := by
  unfold blockWt mirrorS
  have hmp_ndvd : (m * p) % h ≠ 0 := by
    intro h0
    have hdvd : h ∣ p * m := by
      rw [Nat.mul_comm p m]; exact Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime h p := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd
    have hdm : h ∣ m := hcop.dvd_of_dvd_mul_left hdvd
    exact hndvd (Nat.mod_eq_zero_of_dvd hdm)
  have hnotboth : ¬ (i % (2 * h) = h ∧ (i + m) % (2 * h) = h) := by
    rintro ⟨h1, h2⟩
    have h1h : i % h = 0 := by
      have hq := Nat.div_add_mod i (2 * h)
      have : i = h * (2 * (i / (2 * h)) + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm h 2]; omega
      rw [this, Nat.mul_mod_right]
    have h2h : (i + m) % h = 0 := by
      have hq := Nat.div_add_mod (i + m) (2 * h)
      have : i + m = h * (2 * ((i + m) / (2 * h)) + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm h 2]; omega
      rw [this, Nat.mul_mod_right]
    have hm0 : m % h = 0 := by
      have : (i + m) % h = (i % h + m % h) % h := Nat.add_mod i m h
      rw [h1h, h2h, Nat.zero_add, Nat.mod_mod] at this
      exact this.symm
    exact hndvd hm0
  have hmult_h : ∀ t, t % (2 * h) = h → 1 ≤ (t * p) / h ∧ (t * p) % h = 0 := by
    intro t ht
    have hq := Nat.div_add_mod t (2 * h)
    let k := 2 * (t / (2 * h)) + 1
    have ht_eq : t = h * k := by
      dsimp [k]
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm h 2]; omega
    have htp : t * p = h * (k * p) := by
      calc t * p = (h * k) * p := congrArg (· * p) ht_eq
        _ = h * (k * p) := Nat.mul_assoc h k p
    constructor
    · rw [htp, Nat.mul_div_cancel_left _ (by omega)]
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      exact Nat.mul_le_mul hk1 hp1
    · rw [htp, Nat.mul_mod_right]
  by_cases hi : i % (2 * h) = h
  · have him : (i + m) % (2 * h) ≠ h := fun h => hnotboth ⟨hi, h⟩
    simp only [hi, him, ite_true, ite_false, Nat.sub_zero]
    rcases hmult_h i hi with ⟨hge1, hmod0⟩
    let qi := (i * p) / h
    have hq := Nat.div_add_mod (i * p) h
    have hip_eq : i * p = h * qi := by dsimp [qi]; omega
    have hsum : (i + m) * p = h * qi + m * p := by
      rw [Nat.add_mul, hip_eq]
    have hdiv_sum : ((i + m) * p) / h = qi + (m * p) / h := by
      rw [hsum, Nat.mul_add_div (by omega)]
    dsimp [qi] at hdiv_sum
    rw [hdiv_sum]
    generalize (i * p) / h = A at hge1 ⊢
    generalize (m * p) / h = B
    omega
  · by_cases him : (i + m) % (2 * h) = h
    · simp only [hi, him, ite_true, ite_false, Nat.sub_zero]
      rcases hmult_h (i + m) him with ⟨hge1, hmod0⟩
      have hq1 := Nat.div_add_mod ((i + m) * p) h
      have hq2 := Nat.div_add_mod (i * p) h
      have hq3 := Nat.div_add_mod (m * p) h
      have hm2 : (i * p) % h < h := Nat.mod_lt _ (by omega)
      have hm3 : (m * p) % h < h := Nat.mod_lt _ (by omega)
      have hadd : (i + m) * p = i * p + m * p := Nat.add_mul i m p
      have hsum_mod : (i * p) % h + (m * p) % h = h := by
        have h1 : (i * p + m * p) % h = 0 := by rw [← hadd]; exact hmod0
        have h2 : ((i * p) % h + (m * p) % h) % h = 0 := by
          rw [← Nat.add_mod]; exact h1
        by_cases hlt : (i * p) % h + (m * p) % h < h
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · by_cases heq : (i * p) % h + (m * p) % h = h
          · exact heq
          · exfalso
            have hsub : ((i * p) % h + (m * p) % h) % h = (i * p) % h + (m * p) % h - h := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
      have hdiv_eq : ((i + m) * p) / h = (i * p) / h + (m * p) / h + 1 := by
        have htot : h * (((i + m) * p) / h) = h * ((i * p) / h + (m * p) / h + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) htot
      rw [hdiv_eq]
      generalize (i * p) / h = A
      generalize (m * p) / h = B
      omega
    · simp only [hi, him, ite_false, Nat.sub_zero]
      have hb := christoffel_blockWt_bounds h p 0 i m (by omega)
      unfold blockWt christoffelS at hb
      simp only [Nat.add_zero, Nat.zero_div, Nat.sub_zero] at hb
      exact hb
