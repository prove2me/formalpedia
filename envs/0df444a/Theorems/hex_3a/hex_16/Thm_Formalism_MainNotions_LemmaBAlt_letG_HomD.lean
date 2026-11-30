-- Prove2me | Theorems.hex_3a.hex_16.Thm_Formalism_MainNotions_LemmaBAlt_letG_HomD
-- name    : Formalism.MainNotions.LemmaBAlt.letG_HomD
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:50:54.189186+00:00
-- url     : https://prove2.me/theorems/3a165637-c292-52d8-a483-488cfc0458a6
-- title:
--   Lemma BAlt: let G Hom D
-- statement:
--   The Lemma BAlt construction uses the let G Hom D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L275-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L275-L280

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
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
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.letG_HomD (LL : LiftLetters (Fin N)) (g : Matrix (Fin k) (Fin k) (WF p f)) (i : Fin N) (b : Fin k) :
    HomD (eI i) (letG p f (O := O) LL g i b) := by sorry
