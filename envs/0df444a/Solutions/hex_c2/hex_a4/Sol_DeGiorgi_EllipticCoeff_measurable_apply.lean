-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.measurable_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:37:43.771779+00:00
-- url     : https://prove2.me/submissions/200a060b-1196-4dd4-863a-dd3d3d666cbc

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)
namespace DeGiorgi.EllipticCoeff
theorem _root_.solution (i j : Fin d) :
    Measurable (fun x => A.a x i j) :=
  A.measurable_comp i j
end DeGiorgi.EllipticCoeff
