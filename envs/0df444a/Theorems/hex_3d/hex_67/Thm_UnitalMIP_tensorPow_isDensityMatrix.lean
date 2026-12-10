-- Prove2me | Theorems.hex_3d.hex_67.Thm_UnitalMIP_tensorPow_isDensityMatrix
-- name    : UnitalMIP.tensorPow_isDensityMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:35:09.816479+00:00
-- url     : https://prove2.me/theorems/3d6713bc-57f9-5a85-9d63-9c8a0134ae81
-- title:
--   Lemma `UnitalMIP.tensorPow_isDensityMatrix`
-- statement:
--   The Lean lemma `UnitalMIP.tensorPow_isDensityMatrix`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   QAlgorithms.IsDensityMatrix (tensorPow ψ n)
-- source:
--   arXiv:2609.39318, Section 2 -- tensor-power identities for states and for the maximally entangled operator.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder

theorem UnitalMIP.tensorPow_isDensityMatrix {dA dB : Type} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {ψ : Matrix (dA × dB) (dA × dB) ℂ}
    (hψ : QAlgorithms.IsDensityMatrix ψ) (n : ℕ) : QAlgorithms.IsDensityMatrix (tensorPow ψ n) := by sorry
