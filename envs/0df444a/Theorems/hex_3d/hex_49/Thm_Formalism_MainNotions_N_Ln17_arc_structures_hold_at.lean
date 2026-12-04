-- Prove2me | Theorems.hex_3d.hex_49.Thm_Formalism_MainNotions_N_Ln17_arc_structures_hold_at
-- name    : Formalism.MainNotions.N.Ln17.arc_structures_hold_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:26:50.449894+00:00
-- url     : https://prove2.me/theorems/3d49854b-2f05-5cfe-aa55-f952c197e83a
-- title:
--   Ln17: arc structures hold at
-- statement:
--   The Ln17 construction uses the arc structures hold at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcStructuresThreeHold.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcStructuresThreeHold.lean#L32-L37

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_42.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FinrankEqOneOfBijectiveBis
import Definitions.hex_ba.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulPowDifferenceIdentity
import Definitions.hex_5f.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LetterWindowBoundedBelow
import Definitions.hex_65.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcStructuresThreeHold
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)

theorem Formalism.MainNotions.N.Ln17.arc_structures_hold_at {CR CA CB CK : ℝ} (hU : AdmBoundsB D HW F Cm CR CA CB CK) (hJ : UsedJ D HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL) (hK : CaseA K LL) :
    Formalism.MainNotions.N.FrobeniusPowerSeries.ArcSecMapCore ((HW l).W K 1 LL hG) ∧ Formalism.MainNotions.N.FrobeniusPowerSeries.ArcGamLiftCore ((HW l).W K 1 LL hG) ∧
      Formalism.MainNotions.N.FrobeniusPowerSeries.HorFrameCore ((HW l).W K 1 LL hG) ∧ Formalism.MainNotions.N.FrobeniusPowerSeries.ArcFilLowCore ((HW l).W K 1 LL hG) := by sorry
