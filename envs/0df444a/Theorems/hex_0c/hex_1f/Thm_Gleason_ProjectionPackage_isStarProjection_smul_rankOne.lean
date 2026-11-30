-- Prove2me | Theorems.hex_0c.hex_1f.Thm_Gleason_ProjectionPackage_isStarProjection_smul_rankOne
-- name    : Gleason.ProjectionPackage.isStarProjection_smul_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:46:15.765727+00:00
-- url     : https://prove2.me/theorems/0c1fe076-a322-45e2-8e56-820089ad426b
-- title:
--   Projection Package: is Star Projection smul rank One
-- statement:
--   The weighted rank-one `λ • |b⟩⟨b|` with `λ ∈ {0, 1}` is a projection.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L203-L207
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean#L203-L207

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
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.isStarProjection_smul_rankOne {l : ℝ} (hl : l = 0 ∨ l = 1)
    {b : EuclideanSpace ℂ (Fin N)} (hb : ‖b‖ = 1) : IsStarProjection (l • rankOne b) := by sorry
