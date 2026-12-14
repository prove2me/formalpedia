-- Prove2me | Theorems.hex_37.hex_45.Thm_SimpleOmega94_prime_field_omega_ge_nine_quarters
-- name    : SimpleOmega94.prime_field_omega_ge_nine_quarters
-- status  : Open
-- author  : @marwahaha
-- created : 2026-12-14T09:08:14.393433+00:00
-- url     : https://prove2.me/theorems/3745da65-3b0d-533d-a366-143046864474
-- title:
--   Lower bound $\omega_{\mathbb{F}_p} \ge 9/4$ over prime fields
-- statement:
--   For every prime $p$, the square matrix multiplication exponent over the finite prime field $\mathbb{F}_p = \mathrm{ZMod}\,p$ satisfies
--
--   $$\omega_{\mathbb{F}_p} \ge \frac{9}{4}.$$
--
--   Together with prime-field specialization (`SimpleOmega94.prime_field_specialization`), this implies $\omega_F \ge 9/4$ over every field $F$.
-- source:
--   Self-contained proof of omega = 9/4, Sections 3-8

import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

namespace SimpleOmega94

theorem prime_field_omega_ge_nine_quarters (p : ℕ) [Fact (Nat.Prime p)] :
    (9 : ℝ) / 4 ≤ MME.matMulExp (ZMod p) := by
  sorry

end SimpleOmega94
