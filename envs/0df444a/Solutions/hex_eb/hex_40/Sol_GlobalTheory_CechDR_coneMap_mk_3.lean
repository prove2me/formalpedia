-- Prove2me | solution 3 for GlobalTheory.CechDR.coneMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:02:54.785832+00:00
-- url     : https://prove2.me/submissions/e577ef4f-d206-4a19-80fb-f8d8d3ff1856

import Mathlib
import Definitions.hex_2c.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechDeRhamTotalDifferentialOneFunctionPart
import Definitions.hex_35.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechDeRhamCoefMapOneFormsRestrictAlongFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.CechDR
open CatCoh
universe v u v' u' v'' u''
variable (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
variable {R B} {C : Type u} [Category.{v} C] {F : C ⥤ CommAlgCat.{0} R}
  (e : ∀ T : C, B →ₐ[R] F.obj T) (he : ∀ ⦃T T' : C⦄ (φ : T ⟶ T') (b : B), mp F φ (e T b) = e T' b)
theorem solution (ω : LinearMap.ker (dOne R B)) :
    coneMap e he (Submodule.Quotient.mk ω) = ofForm F (coneForm e he ω) := by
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
  | (try unfold coneMap; try unfold Submodule.Quotient.mk; try unfold ofForm; first | rfl | ring | abel | norm_num | simp_all | grind)
