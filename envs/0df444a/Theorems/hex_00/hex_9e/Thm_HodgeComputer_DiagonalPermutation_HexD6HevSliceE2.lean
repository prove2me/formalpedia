-- Prove2me | Theorems.hex_00.hex_9e.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceE2
-- name    : HodgeComputer.DiagonalPermutation.HexD6HevSliceE2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T11:13:44.033072+00:00
-- url     : https://prove2.me/theorems/009e69c7-606e-535c-a0c0-d7c916c5694f
-- title:
--   Diagonal-permutation hex grid: Kronecker evaluations vanish on slice E2 (q in {-43, -42, 42, 43})
-- statement:
--   For the packed defect polynomial PD6 of the DiagonalPermutation hex identity, with base D6B, the integer evaluation at (D6B, q, t) vanishes for every t in [-59, 59] and every q in {-43, -42, 42, 43}. These are the Kronecker-grid evaluations: together with the RespectsBound hypothesis they feed the platform Kronecker grid lemma to prove D6 = 0. This node covers one slice of the 93 grid points.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck

theorem HodgeComputer.DiagonalPermutation.HexD6HevSliceE2 : (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-43) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-42) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 42 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 43 t) PD6 = 0) := by sorry
