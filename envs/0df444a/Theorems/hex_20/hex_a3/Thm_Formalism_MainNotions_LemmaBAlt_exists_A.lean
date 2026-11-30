-- Prove2me | Theorems.hex_20.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_exists_A
-- name    : Formalism.MainNotions.LemmaBAlt.exists_A
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:15:08.166747+00:00
-- url     : https://prove2.me/theorems/20a31c0b-f222-5e11-be52-1464479f5ba6
-- title:
--   Lemma BAlt: exists A
-- statement:
--   The Lemma BAlt construction uses the exists A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L251-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L251-L282

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]

theorem Formalism.MainNotions.LemmaBAlt.exists_A {ι : Type} (S : UniformizedDVR p O) (LL : LiftLetters ι) (r : ℕ)
    (g g' : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (hg' : IsGLW g')
    (h : ratPlane p f r g = ratPlane p f r g') (l : ι) (c b : Fin k) :
    ∃ A : O, dW O S.w LL r l b * A = dW O S.w LL r l c * NO p f O LL g g' l c b := by sorry
