-- Prove2me | Theorems.hex_02.hex_f3.Thm_KKP_positive_compression_le
-- name    : KKP.positive_compression_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:46.362586+00:00
-- url     : https://prove2.me/theorems/02f3e188-4306-5755-abe9-58d34439f305
-- title:
--   KKP: positive compression le
-- statement:
--   A positive two-dimensional compression is controlled by the actual positive spectrum.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Compression.lean#L21-L66
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Compression.lean#L21-L66

module
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem KKP.positive_compression_le (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (Q : Matrix n (Fin 2) ℝ) (hQ : Qᵀ * Q = 1)
    (hC : (Qᵀ * A * Q).PosSemidef) :
    BN.inner (Qᵀ * A * Q) (Qᵀ * A * Q) ≤ BN.F hA := by sorry
