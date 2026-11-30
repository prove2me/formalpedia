-- Prove2me | Theorems.hex_42.hex_04.Thm_Formalism_MainNotions_N_Ln34_local_form_of_three_inputs
-- name    : Formalism.MainNotions.N.Ln34.local_form_of_three_inputs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:57:40.740075+00:00
-- url     : https://prove2.me/theorems/4204a0f3-e4ab-5a8f-9a63-fc284c208ea9
-- title:
--   Ln34: local form of three inputs
-- statement:
--   The Ln34 construction uses the local form of three inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalFormOfThreeInputs.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalFormOfThreeInputs.lean#L67-L69

import Definitions.hex_3a.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfGoodExtensions
import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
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

theorem Formalism.MainNotions.N.Ln34.local_form_of_three_inputs (D : D7) (hG : genR D) (hL : liftR D) (hK : killR D) : LocalTheoremAtGoodExtensions D := by sorry
