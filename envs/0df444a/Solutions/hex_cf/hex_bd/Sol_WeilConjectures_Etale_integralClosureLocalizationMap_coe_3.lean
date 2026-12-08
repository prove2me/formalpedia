-- Prove2me | solution 3 for WeilConjectures.Etale.integralClosureLocalizationMap_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:29.733772+00:00
-- url     : https://prove2.me/submissions/5fc4465b-ce8d-4eff-ae26-43b216ebe2fb

import Mathlib
import Definitions.hex_43.hex_91.Def_WeilConjectures_Etale_IntegralClosureLocalizationMapOfLocalization
import Definitions.hex_ad.hex_3e.Def_WeilConjectures_Etale_IsUnramifiedAtOfIntegralClosureLocalizationDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
variable {R Y Rₘ Yₘ : Type} [CommRing R] [CommRing Y] [Algebra R Y] (M : Submonoid R)
  [CommRing Rₘ] [CommRing Yₘ] [Algebra R Rₘ] [IsLocalization M Rₘ] [Algebra Y Yₘ] [Algebra R Yₘ]
  [Algebra Rₘ Yₘ] [IsScalarTower R Y Yₘ] [IsScalarTower R Rₘ Yₘ]
theorem solution (y : integralClosure R Y) :
    (integralClosureLocalizationMap_ofLocalization (R := R) (Y := Y) (Rₘ := Rₘ) (Yₘ := Yₘ) y : Yₘ) = algebraMap Y Yₘ y := by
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
  | (try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
