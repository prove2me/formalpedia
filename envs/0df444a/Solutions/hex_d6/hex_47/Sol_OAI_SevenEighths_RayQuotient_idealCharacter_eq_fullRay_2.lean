-- Prove2me | solution 2 for OAI.SevenEighths.RayQuotient.idealCharacter_eq_fullRay
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:46:09.054696+00:00
-- url     : https://prove2.me/submissions/dd6a135a-1052-4b65-ad7d-6fddfc769aaf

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
