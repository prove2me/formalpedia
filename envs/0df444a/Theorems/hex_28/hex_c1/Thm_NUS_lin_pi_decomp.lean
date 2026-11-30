-- Prove2me | Theorems.hex_28.hex_c1.Thm_NUS_lin_pi_decomp
-- name    : NUS.lin_pi_decomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:21:50.449433+00:00
-- url     : https://prove2.me/theorems/28c170c0-54f1-4d5e-aa52-183ef7c3ba3b
-- title:
--   NUS: lin pi decomp
-- statement:
--   A `ℤ`-linear functional on `ℤⁿ` is determined by its values on the coordinate
--   vectors.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L61-L70
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L61-L70

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.lin_pi_decomp {n : ℕ} (ℓ : (Fin n → ℤ) →ₗ[ℤ] ℤ) (w : Fin n → ℤ) :
    ℓ w = ∑ i, w i * ℓ (Pi.single i 1) := by sorry
