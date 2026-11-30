-- Prove2me | Theorems.hex_22.hex_f9.Thm_Matrix_IsHermitian_eq_sum_eigenvalues_smul_rankOne
-- name    : Matrix.IsHermitian.eq_sum_eigenvalues_smul_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:43:06.311237+00:00
-- url     : https://prove2.me/theorems/22f947e3-7c04-4191-8c27-4a5d6af5832a
-- title:
--   Is Hermitian: eq sum eigenvalues smul rank One
-- statement:
--   **Spectral resolution as a sum of rank-ones:** `A = ∑ᵢ λᵢ |bᵢ⟩⟨bᵢ|` over the eigenvector
--   basis of a Hermitian matrix.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L166-L174
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L166-L174

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}

theorem Matrix.IsHermitian.eq_sum_eigenvalues_smul_rankOne {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    A = ∑ i, hA.eigenvalues i • rankOne (hA.eigenvectorBasis i) := by sorry
