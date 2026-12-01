-- Prove2me | Theorems.hex_3e.hex_bd.Thm_KKPSpectral_BN_F_adjMatrix_eq
-- name    : KKPSpectral.BN.F_adjMatrix_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:51:08.792094+00:00
-- url     : https://prove2.me/theorems/3ebda612-87bd-5226-bc50-73a0686830f3
-- title:
--   BN: F adj Matrix eq
-- statement:
--   **SP16.** On a noncomplete graph the positive-part squares in `F` are
--   `lambda1 ^ 2` and `lambda2 ^ 2`.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L345-L352
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L345-L352

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.F_adjMatrix_eq [Nontrivial V] (hG : G ≠ ⊤) :
    F (G.isHermitian_adjMatrix ℝ) = lambda1 G ^ 2 + lambda2 G ^ 2 := by sorry

alias «BN».«F_adjMatrix_eq» := KKPSpectral.BN.F_adjMatrix_eq
