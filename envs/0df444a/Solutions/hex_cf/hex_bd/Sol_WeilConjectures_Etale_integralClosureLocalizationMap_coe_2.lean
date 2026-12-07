-- Prove2me | solution 2 for WeilConjectures.Etale.integralClosureLocalizationMap_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:01:59.254579+00:00
-- url     : https://prove2.me/submissions/91c7ce11-2353-42fb-9b08-e921f94ea319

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
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
