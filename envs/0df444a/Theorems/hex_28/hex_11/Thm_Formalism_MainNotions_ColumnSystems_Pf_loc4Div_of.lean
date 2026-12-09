-- Prove2me | Theorems.hex_28.hex_11.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Div_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.loc4Div_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:43:18.838314+00:00
-- url     : https://prove2.me/theorems/28111271-d61c-50a7-a1f2-1f4556beb2d8
-- title:
--   Pf: loc4 Div of
-- statement:
--   The Pf construction uses the loc4 Div of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Loc4DivOf.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Loc4DivOf.lean#L39-L51

import Definitions.hex_b1.hex_64.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LiftSubstStart
import Definitions.hex_51.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4DivOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.ColumnSystems.Pf.loc4Div_of (h : LocalResidueBound) : LocalDivisibilityBound := by sorry
