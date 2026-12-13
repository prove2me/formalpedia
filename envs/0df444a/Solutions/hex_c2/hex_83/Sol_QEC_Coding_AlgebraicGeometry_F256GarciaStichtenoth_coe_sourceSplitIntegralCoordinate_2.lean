-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_sourceSplitIntegralCoordinate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:31.771486+00:00
-- url     : https://prove2.me/submissions/33feeb6b-a838-4c9e-a437-ce912bf91da2

import Definitions.hex_6f.hex_4a.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceSplitAlgebra
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Definitions.hex_e7.hex_78.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceSplitIntegralClosure
set_option autoImplicit false
open Polynomial
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {K : Type*} [Field K] [Algebra F256 K]
theorem solution
    (Q : RationalPlace F256 K) (P : GlobalPlace F256 K) (x : K)
    (hx : P.order x = -1)
    (hregular : GlobalPlace.RegularAt Q.place x)
    (hsplit : galoisBaseWValue (Q.evaluateRegular x hregular) ≠ 0) :
    (sourceSplitIntegralCoordinate Q P x hx hregular hsplit :
        SourceStepField P x hx) = sourceStepCoordinate P x hx := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold SourceStepField; try unfold sourceStepCoordinate; first | rfl | simp_all | ring | omega | grind | aesop)
