-- Prove2me | Theorems.hex_20.hex_61.Thm_OTPPerfectSecrecy_no_information_leakage
-- name    : OTPPerfectSecrecy.no_information_leakage
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:43:17.249597+00:00
-- url     : https://prove2.me/theorems/20617156-982f-5977-a769-dafc635425e5
-- title:
--   Bayes posterior equals prior when the ciphertext has positive probability
-- statement:
--   For every bit length, message PMF, plaintext, and ciphertext, if the marginal probability of that ciphertext is nonzero, then the displayed posterior mass equals the prior mass.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/PerfectSecrecy.lean, lines 359–371; dependencies: https://github.com/formalverification/lean4crypto/tree/46fc1fa8403c240958a5f7e607ee707aadc986fd/OTP

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

namespace OTPPerfectSecrecy
theorem no_information_leakage {n : Nat} (μM : PMF (Plaintext n))
    (m : Plaintext n) (c : Ciphertext n)
    (h_pos : (μC μM) c ≠ 0) :
    ((μC_M m c : ENNReal) * (μM m : ENNReal)) / (μC μM) c = (μM m : ENNReal) := by sorry
end OTPPerfectSecrecy
