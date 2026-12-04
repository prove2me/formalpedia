-- Prove2me | Theorems.hex_11.hex_79.Thm_OTPPerfectSecrecy_perfect_secrecy_clean
-- name    : OTPPerfectSecrecy.perfect_secrecy_clean
-- status  : Proved
-- author  : @LG
-- created : 2026-12-04T19:42:50.440738+00:00
-- url     : https://prove2.me/theorems/1179fb4b-7b46-57ca-8037-cbead9814fe3
-- title:
--   Ciphertext distribution is independent of the message
-- statement:
--   For every bit length, arbitrary message PMF, fixed plaintext, and ciphertext, the ciphertext probability obtained by fixing that plaintext equals the marginal ciphertext probability.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/PerfectSecrecy.lean, lines 342–357; dependencies: https://github.com/formalverification/lean4crypto/tree/46fc1fa8403c240958a5f7e607ee707aadc986fd/OTP

import Mathlib
import Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel

namespace OTPPerfectSecrecy
theorem perfect_secrecy_clean {n : Nat} (μM : PMF (Plaintext n))
    (m : Plaintext n) (c : Ciphertext n) :
    (μC_M m c : ENNReal) = (μC μM) c := by sorry
end OTPPerfectSecrecy
