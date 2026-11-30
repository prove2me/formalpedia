-- Prove2me | Theorems.hex_23.hex_98.Thm_Formalism_MainNotions_dGamSize_of_dvd
-- name    : Formalism.MainNotions.dGamSize_of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:55:11.513546+00:00
-- url     : https://prove2.me/theorems/2398ea00-0235-5206-a500-e98d62d8ac18
-- title:
--   Main Notions: d Gam Size of dvd
-- statement:
--   The Main Notions construction uses the d Gam Size of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/DesignExistsOfChoices.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/DesignExistsOfChoices.lean#L46-L52

import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions

theorem Formalism.MainNotions.dGamSize_of_dvd {eps : ℝ} (Fm : FamP eps) (h : DGamDvdF Fm) : DGamSize Fm := by sorry
