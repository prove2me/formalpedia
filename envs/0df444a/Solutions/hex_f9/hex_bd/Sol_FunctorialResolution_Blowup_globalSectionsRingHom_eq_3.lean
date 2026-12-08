-- Prove2me | solution 3 for FunctorialResolution.Blowup.globalSectionsRingHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:08:30.260041+00:00
-- url     : https://prove2.me/submissions/f4e08ffe-153d-46cb-a680-64627a2d6be5

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
import Definitions.hex_97.hex_40.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversalLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.Blowup
universe u v
variable {R : Type u} [CommRing R]
theorem solution {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) :
    globalSectionsRingHom g = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom := by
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
  | (try unfold globalSectionsRingHom; try unfold Scheme; try unfold CommRingCat.of; first | rfl | ring | abel | norm_num | simp_all | grind)
