-- Prove2me | Theorems.hex_0f.hex_ae.Thm_BuenoPerez2026_tau_mul
-- name    : BuenoPerez2026.tau_mul
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:25:42.182117+00:00
-- url     : https://prove2.me/theorems/0fae95f0-105f-5f97-a51b-b6d8f32d00b5
-- title:
--   tau_n (n - tau_n) = n - 2
-- statement:
--   The two roots tau_n and n - tau_n of p_n have product n - 2.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Section 3

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem tau_mul (n : ℕ) : tau n * (n - tau n) = n - 2 := by
  sorry

end BuenoPerez2026
