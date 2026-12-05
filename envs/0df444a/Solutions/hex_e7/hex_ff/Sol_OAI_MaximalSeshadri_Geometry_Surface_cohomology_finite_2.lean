-- Prove2me | solution 2 for OAI.MaximalSeshadri.Geometry.Surface.cohomology_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:07:17.209686+00:00
-- url     : https://prove2.me/submissions/56671d18-d63e-452c-b7c4-eb98ee42c461

import Theorems.hex_8a.hex_e6.Thm_OAI_MaximalSeshadri_Geometry_Surface_cohomology_finite_s01
import Mathlib
import Definitions.hex_7e.hex_11.Def_MaximalSeshadriConstants
import Definitions.hex_28.hex_e5.Def_SeshadriPrelim6

namespace OAI

section

namespace MaximalSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MaximalSeshadri.Frames MaximalSeshadri.Projective


theorem _root_.solution (S : Surface) (A : LineBundle S.scheme) (hA : A.IsAmple)
    (L : LineBundle S.scheme) (n : ℕ) :
    letI := Module.compHom (cohomology L.sheaf n) (baseScalars S.structureMap)
    Module.Finite ℂ (cohomology L.sheaf n) := by
  first
  | exact _root_.OAI.MaximalSeshadri.Geometry.Surface.cohomology_finite_s01 S A hA L n
  | apply _root_.OAI.MaximalSeshadri.Geometry.Surface.cohomology_finite_s01 <;> assumption

end
end MaximalSeshadri.Geometry
end
end OAI

