-- Prove2me | Theorems.hex_3d.hex_d4.Thm_Gleason_conj_star_dotProduct_mulVec
-- name    : Gleason.conj_star_dotProduct_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:46:03.670808+00:00
-- url     : https://prove2.me/theorems/3dd4acb4-3c6b-4c5f-a143-7065460168c7
-- title:
--   Gleason: conj star dot Product mul Vec
-- statement:
--   The quadratic form of a Hermitian matrix is conjugation invariant (real).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L64-L66
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L64-L66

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

theorem Gleason.conj_star_dotProduct_mulVec {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (x : Fin N → ℂ) : conj (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by sorry
