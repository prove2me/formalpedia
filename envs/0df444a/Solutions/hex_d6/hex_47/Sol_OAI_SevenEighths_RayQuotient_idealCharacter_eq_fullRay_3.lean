-- Prove2me | solution 3 for OAI.SevenEighths.RayQuotient.idealCharacter_eq_fullRay
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:21.234195+00:00
-- url     : https://prove2.me/submissions/ebdc826d-9279-4bd2-802c-8e6ee4bec11b

import Definitions.hex_96.hex_eb.Def_OAI_NumberTheory_DirichletL_RayOrthogonality
import Definitions.hex_47.hex_85.Def_OAI_NumberTheory_DirichletL_RayQuotient
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.RayQuotient
open SevenEighths.RayOrthogonality
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A] (M : Ideal A) [Finite (A ⧸ M)]
    (H : Subgroup (A ⧸ M)ˣ) (hH : globalUnits M ≤ H)
include hH
variable [IsDomain A] [IsPrincipalIdealRing A]
theorem solution (χ : Characters M H) :
    idealCharacter M H hH χ = RayOrthogonality.idealCharacter M (toFullRay M H hH χ) := by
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
  | (try unfold idealCharacter; try unfold RayOrthogonality.idealCharacter; try unfold toFullRay; first | rfl | ring | abel | norm_num | simp_all | grind)
