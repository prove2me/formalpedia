-- Prove2me | solution 1 for OTPPerfectSecrecy.ciphertext_pmf_uniform
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:37:41.205496+00:00
-- url     : https://prove2.me/submissions/8adfce75-b83e-4e93-b844-1b8ea6116376

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

open OTPPerfectSecrecy

lemma otp_xor_xor {n : Nat} (a b : List.Vector Bool n) :
    List.Vector.map₂ Bool.xor a (List.Vector.map₂ Bool.xor a b) = b := by
  apply List.Vector.ext
  intro i
  rw [List.Vector.get_map₂, List.Vector.get_map₂]
  cases a.get i <;> cases b.get i <;> rfl

lemma otp_encrypt_encrypt {n : Nat} (m : Plaintext n) (c : Ciphertext n) :
    encrypt m (encrypt m c) = c :=
  otp_xor_xor m c

lemma otp_μC_eq_bind {n : Nat} (μM : PMF (Plaintext n)) :
    μC μM = μM.bind (fun m => μC_M m) := by
  simp only [μC, μMK, μC_M, PMF.bind_bind, PMF.bind_map]
  rfl

lemma otp_law_total {n : Nat} (μM : PMF (Plaintext n)) (c : Ciphertext n) :
    (μC μM) c = ∑' m, (μM m : ENNReal) * (μC_M m c : ENNReal) := by
  rw [otp_μC_eq_bind, PMF.bind_apply]

lemma otp_cond_uniform {n : Nat} (m : Plaintext n) (c : Ciphertext n) :
    (μC_M m c : ENNReal) = (Fintype.card (Key n) : ENNReal)⁻¹ := by
  rw [μC_M, PMF.map_apply]
  have h : ∀ k : Key n, (c = encrypt m k) ↔ (k = encrypt m c) := by
    intro k
    constructor
    · rintro rfl; exact (otp_encrypt_encrypt m k).symm
    · rintro rfl; exact (otp_encrypt_encrypt m c).symm
  rw [tsum_eq_single (show Key n from encrypt m c)]
  · rw [if_pos (otp_encrypt_encrypt m c).symm]
    exact PMF.uniformOfFintype_apply _
  · intro k hk
    rw [if_neg (fun hc => hk ((h k).1 hc))]

lemma otp_prob_uniform {n : Nat} (μM : PMF (Plaintext n)) (c : Ciphertext n) :
    (μC μM) c = (Fintype.card (Key n) : ENNReal)⁻¹ := by
  rw [otp_law_total]
  simp_rw [otp_cond_uniform]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma otp_pmf_uniform {n : Nat} (μM : PMF (Plaintext n)) :
    μC μM = PMF.uniformOfFintype (Ciphertext n) := by
  ext c
  rw [otp_prob_uniform, PMF.uniformOfFintype_apply]
  rfl

theorem solution {n : Nat} (μM : PMF (Plaintext n)) :
    μC μM = PMF.uniformOfFintype (Ciphertext n) :=
  otp_pmf_uniform μM
