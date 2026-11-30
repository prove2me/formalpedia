-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.Wd.dvd_cancel_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:47:25.563526+00:00
-- url     : https://prove2.me/submissions/dbf061ac-5086-4b16-984e-5c0585603ab6

import Mathlib
import Definitions.hex_82.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_DvdOfDvdImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Wd
open PowerSeries
variable {O LL : Type} [CommRing O] [IsDomain O] [Field LL] [Algebra O LL]
  (hinj : Function.Injective (algebraMap O LL)) (l : O)
  (ψ : PowerSeries O →+* PowerSeries LL) (hψC : ∀ o : O, ψ (PowerSeries.C o) = PowerSeries.C (algebraMap O LL o))
  (u : PowerSeries LL) (hu : IsUnit u) (hψ : ψ (PowerSeries.X + PowerSeries.C l) = PowerSeries.X * u)
include hinj hψC hu hψ
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.Wd
theorem _root_.solution {k : ℕ} {f : PowerSeries LL} (h : PowerSeries.X ^ k ∣ u * f) :
    PowerSeries.X ^ k ∣ f := by
  have dvd_of_dvd_isUnit_mul_lemma {R : Type _} [CommRing R] {u f g : R} (hu : IsUnit u)
      (h : g ∣ u * f) : g ∣ f := by
    obtain ⟨v, rfl⟩ := hu
    have e : f = ↑v⁻¹ * (↑v * f) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [e]
    exact dvd_mul_of_dvd_right h _
  exact
       dvd_of_dvd_isUnit_mul_lemma hu h
end Formalism.MainNotions.N.Pv.LocalLengthBound.Wd
