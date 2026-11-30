-- Prove2me | Theorems.hex_38.hex_50.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_lenT_le_R
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.lenT_le_R
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:17.606123+00:00
-- url     : https://prove2.me/theorems/3850f6eb-8179-5a6e-8804-a26221be972a
-- title:
--   Setup A: len T le R
-- statement:
--   The Setup A construction uses the len T le R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LenTLeThree.lean#L344-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LenTLeThree.lean#L344-L354

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {n : ℕ} [NeZero n] (th : ZMod n → Prop)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.lenT_le_R (c : ZMod n) (hc : ¬ th (c + 1)) (R : ℕ)
    (hone : ∀ i, ¬ ∀ u : ℕ, u < R → th (i + (u : ZMod n))) : lenT th c ≤ R := by sorry
