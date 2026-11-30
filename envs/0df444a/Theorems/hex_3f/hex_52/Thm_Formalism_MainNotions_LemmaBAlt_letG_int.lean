-- Prove2me | Theorems.hex_3f.hex_52.Thm_Formalism_MainNotions_LemmaBAlt_letG_int
-- name    : Formalism.MainNotions.LemmaBAlt.letG_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:15:43.889765+00:00
-- url     : https://prove2.me/theorems/3f527e3a-8707-5cbb-b3f0-897f513376fe
-- title:
--   Lemma BAlt: let G int
-- statement:
--   The Lemma BAlt construction uses the let G int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L116-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L116-L123

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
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
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.letG_int (LL : LiftLetters (Fin N)) (g : Matrix (Fin k) (Fin k) (WF p f)) (hg : IsGLW g) (i : Fin N)
    (b : Fin k) : letG p f (O := O) LL g i b ∈ intSub O (Fin N × Fin k) := by sorry
