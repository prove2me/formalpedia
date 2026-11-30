-- Prove2me | Theorems.hex_48.hex_bc.Thm_Gleason_trace_eq_sum_sphere
-- name    : Gleason.trace_eq_sum_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:39:15.602975+00:00
-- url     : https://prove2.me/theorems/48bc2aa3-9bef-4cc4-9f48-246c35afa78b
-- title:
--   Gleason: trace eq sum sphere
-- statement:
--   **The trace is the sum of the quadratic form over the standard basis.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L111-L114
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L111-L114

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

theorem Gleason.trace_eq_sum_sphere (A : Matrix (Fin N) (Fin N) ℂ) :
    A.trace = ∑ i, star (⇑(EuclideanSpace.single i (1 : ℂ)))
      ⬝ᵥ (A *ᵥ ⇑(EuclideanSpace.single i (1 : ℂ))) := by sorry
