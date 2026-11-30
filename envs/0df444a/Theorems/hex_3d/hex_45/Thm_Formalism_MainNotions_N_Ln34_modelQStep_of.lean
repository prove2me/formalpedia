-- Prove2me | Theorems.hex_3d.hex_45.Thm_Formalism_MainNotions_N_Ln34_modelQStep_of
-- name    : Formalism.MainNotions.N.Ln34.modelQStep_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:44.417856+00:00
-- url     : https://prove2.me/theorems/3d452f52-7c1a-5208-976a-bbc8f074dd09
-- title:
--   Ln34: model QStep of
-- statement:
--   The Ln34 construction uses the model QStep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExpansionFormAll.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExpansionFormAll.lean#L52-L53

import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules

theorem Formalism.MainNotions.N.Ln34.modelQStep_of (hL : ModelQLinkStep) (hM : ModelLStep) : ModelQStep := by sorry
