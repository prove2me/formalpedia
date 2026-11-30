-- Prove2me | Theorems.hex_27.hex_27.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_mul
-- name    : Formalism.MainNotions.LemmaBAlt.sigMat_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:52:25.17366+00:00
-- url     : https://prove2.me/theorems/2727d8d6-798c-49df-b901-6240441d7aa9
-- title:
--   Lemma BAlt: sig Mat mul
-- statement:
--   The Lemma BAlt construction uses the sig Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L100-L102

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
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.sigMat_mul (g h : Matrix (Fin k) (Fin k) (WF p f)) (s : ℤ) :
    sigMat p f O (g * h) s = sigMat p f O g s * sigMat p f O h s := by sorry
