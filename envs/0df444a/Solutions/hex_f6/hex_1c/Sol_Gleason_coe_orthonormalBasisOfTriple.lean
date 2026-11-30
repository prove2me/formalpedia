-- Prove2me | solution 1 for Gleason.coe_orthonormalBasisOfTriple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:59:22.754711+00:00
-- url     : https://prove2.me/submissions/3e7b43ec-def1-4768-9988-c761175fe06a

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : Orthonormal ℝ v) : ⇑(orthonormalBasisOfTriple hv) = v :=
  OrthonormalBasis.coe_mk hv _
end Gleason
