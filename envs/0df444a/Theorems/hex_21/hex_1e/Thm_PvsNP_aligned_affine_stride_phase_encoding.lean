-- Prove2me | Theorems.hex_21.hex_1e.Thm_PvsNP_aligned_affine_stride_phase_encoding
-- name    : PvsNP.aligned_affine_stride_phase_encoding
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:16:24.274363+00:00
-- url     : https://prove2.me/theorems/211e1b03-710e-5d99-9db7-9a6bf7836720
-- title:
--   Aligned affine sampling has a fixed inner residue and bounded phase
-- statement:
--   A sampling stride is a product of a factor and an integer multiplier. At starts separated by the time width, the offset inside a source block of size factor times time width times the number of phases has a fixed residue modulo factor times time width. Its quotient by this base is strictly below the number of phases.
-- source:
--   Elementary modular arithmetic for aligned dyadic scan windows.

import Mathlib

theorem PvsNP.aligned_affine_stride_phase_encoding (factor timeWidth oddPart phases origin index : ℕ)
    (factorPositive : 0 < factor) (timePositive : 0 < timeWidth) (phasePositive : 0 < phases) :
    let base := factor * timeWidth
    let offset := (origin + (factor * oddPart) * (timeWidth * index)) % (base * phases)
    ∃ q < phases, offset = q * base + origin % base := by sorry
