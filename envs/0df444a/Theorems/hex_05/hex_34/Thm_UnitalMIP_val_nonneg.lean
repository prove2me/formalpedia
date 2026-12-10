-- Prove2me | Theorems.hex_05.hex_34.Thm_UnitalMIP_val_nonneg
-- name    : UnitalMIP.val_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:34:11.765005+00:00
-- url     : https://prove2.me/theorems/0534a6fc-ba8c-5b54-acee-c7fe78820a33
-- title:
--   Lemma `UnitalMIP.val_nonneg`
-- statement:
--   The Lean lemma `UnitalMIP.val_nonneg`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   0 ≤ val G ρ (povmMats SA) (povmMats SB)
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.val_nonneg {X Y A B dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (G : MIPRE.Game X Y A B) {ρ : Matrix (dA × dB) (dA × dB) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ)
    (SA : X → MIPRE.POVM A dA) (SB : Y → MIPRE.POVM B dB) : 0 ≤ val G ρ (povmMats SA) (povmMats SB) := by sorry
