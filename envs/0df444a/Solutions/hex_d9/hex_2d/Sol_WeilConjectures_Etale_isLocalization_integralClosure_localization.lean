-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_integralClosure_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:59.727374+00:00
-- url     : https://prove2.me/submissions/fff4029e-3318-4ef7-9239-c120c79ce59a

import Mathlib
import Definitions.hex_43.hex_91.Def_WeilConjectures_Etale_IntegralClosureLocalizationMapOfLocalization
import Definitions.hex_ad.hex_3e.Def_WeilConjectures_Etale_IsUnramifiedAtOfIntegralClosureLocalizationDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_integralClosure_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace WeilConjectures.Etale

variable {R Y Rₘ Yₘ : Type} [CommRing R] [CommRing Y] [Algebra R Y] (M : Submonoid R)
  [CommRing Rₘ] [CommRing Yₘ] [Algebra R Rₘ] [IsLocalization M Rₘ] [Algebra Y Yₘ] [Algebra R Yₘ]
  [Algebra Rₘ Yₘ] [IsScalarTower R Y Yₘ] [IsScalarTower R Rₘ Yₘ]

/-- Integral closure commutes with localization -/
theorem _root_.solution
    [IsLocalization (Algebra.algebraMapSubmonoid Y M) Yₘ] :
    letI := (integralClosureLocalizationMap_ofLocalization (R := R) (Y := Y) (Rₘ := Rₘ) (Yₘ := Yₘ)).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R Y) M)
      (integralClosure Rₘ Yₘ) := by
  classical
  letI := (integralClosureLocalizationMap_ofLocalization (R := R) (Y := Y) (Rₘ := Rₘ) (Yₘ := Yₘ)).toAlgebra
  have hcoe : ∀ y : integralClosure R Y,
      ((algebraMap (integralClosure R Y) (integralClosure Rₘ Yₘ) y : integralClosure Rₘ Yₘ) : Yₘ) =
        algebraMap Y Yₘ y := fun _ ↦ rfl
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  ·
    rintro ⟨_, m, hm, rfl⟩
    have hu : IsUnit (algebraMap R Rₘ m) := IsLocalization.map_units Rₘ ⟨m, hm⟩
    obtain ⟨u, hu'⟩ := hu
    refine ⟨⟨algebraMap Rₘ _ u, algebraMap Rₘ _ ↑u⁻¹, ?_, ?_⟩, ?_⟩
    · rw [← map_mul, Units.mul_inv, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
    · apply Subtype.ext
      change algebraMap Rₘ Yₘ u = algebraMap Y Yₘ (algebraMap R Y m)
      rw [hu', ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  ·
    rintro ⟨x, hx⟩
    obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
    obtain ⟨⟨y, ⟨_, t, ht, rfl⟩⟩, hys⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid Y M) ((m : R) • x)
    have hY : algebraMap Y Yₘ y = (m : R) • x * algebraMap R Yₘ t := by
      rw [← hys, IsScalarTower.algebraMap_apply R Y Yₘ]
    have hyint : IsIntegral R (algebraMap Y Yₘ y) := by
      rw [hY]
      exact hmx.mul isIntegral_algebraMap
    obtain ⟨n, hn, hny⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map M hyint
    refine ⟨⟨⟨n • y, hny⟩, ⟨algebraMap R (integralClosure R Y) (n * t * m),
      ⟨n * t * m, M.mul_mem (M.mul_mem hn ht) hm, rfl⟩⟩⟩, ?_⟩
    apply Subtype.ext
    change x * algebraMap Y Yₘ (algebraMap R Y (n * t * m)) = algebraMap Y Yₘ (n • y)
    have e1 : algebraMap Y Yₘ (n • y) = algebraMap R Yₘ n * algebraMap Y Yₘ y := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    have e2 : algebraMap Y Yₘ (algebraMap R Y (n * t * m)) = algebraMap R Yₘ (n * t * m) :=
      (IsScalarTower.algebraMap_apply R Y Yₘ _).symm
    rw [e1, e2, hY, Algebra.smul_def, map_mul, map_mul]
    ring
  ·
    intro a b hab
    have hab' : algebraMap Y Yₘ a = algebraMap Y Yₘ b := congrArg Subtype.val hab
    obtain ⟨⟨_, m, hm, rfl⟩, hm'⟩ :=
      (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid Y M) Yₘ).mp hab'
    refine ⟨⟨algebraMap R (integralClosure R Y) m, m, hm, rfl⟩, Subtype.ext ?_⟩
    exact hm'

end WeilConjectures.Etale
end

end
