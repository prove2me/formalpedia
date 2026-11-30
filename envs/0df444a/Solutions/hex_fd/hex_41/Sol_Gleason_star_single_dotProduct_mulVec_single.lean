-- Prove2me | solution 1 for Gleason.star_single_dotProduct_mulVec_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:47:21.595914+00:00
-- url     : https://prove2.me/submissions/77a68e1b-d657-4c28-88e4-66f0c0fa69aa

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (A : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    star (⇑(EuclideanSpace.single i (1 : ℂ))) ⬝ᵥ (A *ᵥ ⇑(EuclideanSpace.single i (1 : ℂ)))
      = A i i := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]
end Gleason
