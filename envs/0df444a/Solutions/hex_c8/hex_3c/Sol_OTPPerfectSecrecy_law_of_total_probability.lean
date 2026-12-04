-- Prove2me | solution 1 for OTPPerfectSecrecy.law_of_total_probability
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:37:37.494382+00:00
-- url     : https://prove2.me/submissions/49ee819b-1ef4-4295-94d3-495d4a75e9f3

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

open OTPPerfectSecrecy

lemma otp_μC_eq_bind {n : Nat} (μM : PMF (Plaintext n)) :
    μC μM = μM.bind (fun m => μC_M m) := by
  simp only [μC, μMK, μC_M, PMF.bind_bind, PMF.bind_map]
  rfl

lemma otp_law_total {n : Nat} (μM : PMF (Plaintext n)) (c : Ciphertext n) :
    (μC μM) c = ∑' m, (μM m : ENNReal) * (μC_M m c : ENNReal) := by
  rw [otp_μC_eq_bind, PMF.bind_apply]

theorem solution {n : Nat} (μM : PMF (Plaintext n)) (c : Ciphertext n) :
    (μC μM) c = ∑' m, (μM m : ENNReal) * (μC_M m c : ENNReal) :=
  otp_law_total μM c
