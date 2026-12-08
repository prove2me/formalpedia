-- Prove2me | solution 4 for FunctorialResolution.Blowup.idealSheafData_prod_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:02:29.4325+00:00
-- url     : https://prove2.me/submissions/017b6c77-c954-45d4-8f25-6fe7e0affcc7

import Mathlib
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry Opposite
open FunctorialResolution FunctorialResolution.Blowup
theorem solution (X : Scheme.{u}) :
    ([] : List X.IdealSheafData).prod = ⊤ := by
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
  | (try unfold X.IdealSheafData; try unfold prod; first | rfl | simp_all | ring | omega | grind | aesop)
