-- Prove2me | solution 2 for Gleason.star_single_dotProduct_mulVec_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:33:15.385632+00:00
-- url     : https://prove2.me/submissions/de26bfd5-8a6e-4982-9c62-44519d3feee1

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
theorem solution (A : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    star (⇑(EuclideanSpace.single i (1 : ℂ))) ⬝ᵥ (A *ᵥ ⇑(EuclideanSpace.single i (1 : ℂ)))
      = A i i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
