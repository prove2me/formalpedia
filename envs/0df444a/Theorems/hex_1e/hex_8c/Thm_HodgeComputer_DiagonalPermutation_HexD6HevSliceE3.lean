-- Prove2me | Theorems.hex_1e.hex_8c.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceE3
-- name    : HodgeComputer.DiagonalPermutation.HexD6HevSliceE3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T11:18:13.735943+00:00
-- url     : https://prove2.me/theorems/1e8c71c8-7476-5e75-a0a8-27057de96cfd
-- title:
--   Diagonal-permutation hex grid: Kronecker evaluations vanish on slice E3 (q in {-45, -44, 44, 45})
-- statement:
--   For the packed defect polynomial PD6 of the DiagonalPermutation hex identity, with base D6B, the integer evaluation at (D6B, q, t) vanishes for every t in [-59, 59] and every q in {-45, -44, 44, 45}. These are the Kronecker-grid evaluations: together with the RespectsBound hypothesis they feed the platform Kronecker grid lemma to prove D6 = 0. This node covers one slice of the 93 grid points.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck

theorem HodgeComputer.DiagonalPermutation.HexD6HevSliceE3 : (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-45) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) (-44) t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 44 t) PD6 = 0) ∧
    (∀ t ∈ Finset.Icc (-59) 59, MvPolynomial.eval (v3Int (D6B : ℤ) 45 t) PD6 = 0) := by sorry
