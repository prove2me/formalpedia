-- Prove2me | Theorems.hex_33.hex_7f.Thm_VpVnpSeparationCore_xor_involution_and_single_bit_step
-- name    : VpVnpSeparationCore.xor_involution_and_single_bit_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:35:08.254798+00:00
-- url     : https://prove2.me/theorems/337ff32f-3cf7-55fd-a71d-f873252ac96e
-- title:
--   Xor involution and single bit step: Theorem 4 (Universal Arbitrary-Dimension XOR Involution & Unit-Hamming Single-Bit Step):
-- statement:
--   Theorem 4 (Universal Arbitrary-Dimension XOR Involution & Unit-Hamming Single-Bit Step):
--       For EVERY dimension d : Nat, vectors x, y : Fin d -> Bool, and bit index k : Fin d:
--         (a) (x XOR y) XOR y = x;
--         (b) hamming x (flipBit x k) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VpVnpSeparationCore.xor_involution_and_single_bit_step` from `lean/VpVnpSeparationCore.lean` (`ARR-2026-1E5QXZDKD291RAWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint", AIRR.SCIENCE record ARR-2026-1E5QXZDKD291RAWQ, https://airr.science/papers/ARR-2026-1E5QXZDKD291RAWQ/ (DOI: 10.5281/zenodo.24648125) â€” lean/VpVnpSeparationCore.lean#L161-L213

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem VpVnpSeparationCore.xor_involution_and_single_bit_step {d : Nat} (x y : Fin d → Bool) (k : Fin d) :
    (∀ i, vecXor (vecXor x y) y i = x i) ∧
    (hamming x (flipBit x k) = 1) := by sorry
