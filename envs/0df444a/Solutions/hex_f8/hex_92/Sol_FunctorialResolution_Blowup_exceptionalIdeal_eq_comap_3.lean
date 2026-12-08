-- Prove2me | solution 3 for FunctorialResolution.Blowup.exceptionalIdeal_eq_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:10.891004+00:00
-- url     : https://prove2.me/submissions/3ae5c8c6-792f-464c-8d45-341ffa1d3a70

import Mathlib
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open FunctorialResolution FunctorialResolution.Blowup
noncomputable section
theorem solution {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    exceptionalIdeal f Z = Z.comap f := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold exceptionalIdeal; try unfold Z.comap; first | rfl | ring | abel | norm_num | simp_all | grind)
