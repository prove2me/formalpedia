-- Prove2me | Theorems.hex_1c.hex_93.Thm_OTPPerfectSecrecy_conditional_ciphertext_uniform
-- name    : OTPPerfectSecrecy.conditional_ciphertext_uniform
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:41:23.863764+00:00
-- url     : https://prove2.me/theorems/1c939f3e-1033-5068-a3c2-5fe48f008080
-- title:
--   The ciphertext is uniform for each fixed message
-- statement:
--   For every bit length, fixed plaintext, and ciphertext, the fixed-message ciphertext PMF assigns the ciphertext the reciprocal of the number of keys.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/PerfectSecrecy.lean, lines 77–110; dependencies: https://github.com/formalverification/lean4crypto/tree/46fc1fa8403c240958a5f7e607ee707aadc986fd/OTP

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

namespace OTPPerfectSecrecy
theorem conditional_ciphertext_uniform {n : Nat} (m : Plaintext n) (c : Ciphertext n) :
    (μC_M m c : ENNReal) = (Fintype.card (Key n) : ENNReal)⁻¹ := by sorry
end OTPPerfectSecrecy
