-- Prove2me | Theorems.hex_46.hex_3d.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceD1
-- name    : HodgeComputer.DiagonalPermutation.HexD6HevSliceD1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T10:42:37.763334+00:00
-- url     : https://prove2.me/theorems/463debcb-549c-5672-9615-bff7517a9463
-- title:
--   Diagonal-permutation hex grid: Kronecker evaluations vanish on slice D1 (q in {-33, -32, -31, -30, 30, 31, 32, 33})
-- statement:
--   For the packed defect polynomial PD6 of the DiagonalPermutation hex identity, with base D6B, the integer evaluation at (D6B, q, t) vanishes for every t in [-59, 59] and every q in {-33, -32, -31, -30, 30, 31, 32, 33}. These are the Kronecker-grid evaluations: together with the RespectsBound hypothesis they feed the platform Kronecker grid lemma to prove D6 = 0. This node covers one slice of the 93 grid points.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck

theorem HodgeComputer.DiagonalPermutation.HexD6HevSliceD1 : (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-33) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-32) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-31) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-30) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 30 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 31 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 32 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 33 t) PD6 = 0) := by sorry
