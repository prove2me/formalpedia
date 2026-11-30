-- Prove2me | Theorems.hex_37.hex_74.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_inv
-- name    : Formalism.MainNotions.LemmaBAlt.sigMat_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:56:08.628727+00:00
-- url     : https://prove2.me/theorems/3774fc3f-2739-537f-91fb-085312796109
-- title:
--   Lemma BAlt: sig Mat inv
-- statement:
--   The Lemma BAlt construction uses the sig Mat inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L108-L113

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

theorem Formalism.MainNotions.LemmaBAlt.sigMat_inv (g : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (s : ℤ) :
    (sigMat p f O g s)⁻¹ = sigMat p f O g⁻¹ s := by sorry
