-- Prove2me | Theorems.hex_14.hex_18.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Wd_poly_eq_zero
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.Wd.poly_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:57.243803+00:00
-- url     : https://prove2.me/theorems/141893ba-4041-4753-970f-61f2d1d6c43b
-- title:
--   Wd: poly eq zero
-- statement:
--   The Wd construction uses the poly eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/DvdOfDvdImage.lean#L39-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/DvdOfDvdImage.lean#L39-L127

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

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.Wd.poly_eq_zero : ∀ (k : ℕ) (r : Polynomial O), r.degree < k →
    PowerSeries.X ^ k ∣ ψ (r : PowerSeries O) → r = 0 := by sorry
