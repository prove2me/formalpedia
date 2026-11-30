-- Prove2me | Theorems.hex_2d.hex_0f.Thm_Formalism_MainNotions_LemmaBAlt_lift_substitution_coeff_divisible
-- name    : Formalism.MainNotions.LemmaBAlt.lift_substitution_coeff_divisible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:53:17.228621+00:00
-- url     : https://prove2.me/theorems/2d0ff5ed-4d47-4e0e-a390-b592f0451d44
-- title:
--   Lemma BAlt: lift substitution coeff divisible
-- statement:
--   The Lemma BAlt construction uses the lift substitution coeff divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L170-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L170-L178

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.lift_substitution_coeff_divisible {ι : Type} (w : O) (LL : LiftLetters ι) (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p f))
    (hg : IsGLW g) (F : MvPolynomial (ι × Fin k) (KK O)) (hF : InA F) (m : ι × Fin k →₀ ℕ) :
    ∃ a : O, (liftSubst p f O w r LL g F).coeff m = algebraMap O (KK O) (w ^ degUS LL r m * a) := by sorry
