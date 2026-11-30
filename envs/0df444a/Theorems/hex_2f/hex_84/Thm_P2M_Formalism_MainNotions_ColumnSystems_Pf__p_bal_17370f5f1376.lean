-- Prove2me | Theorems.hex_2f.hex_84.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf__p_bal_17370f5f1376
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf__p_bal_17370f5f1376
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:13.857186+00:00
-- url     : https://prove2.me/theorems/2f84755f-f839-50bd-88ff-68fff0468434
-- title:
--   P2 M Formalism Main Notions Column Systems Pf  p bal 17370f5f1376: P2 M Formalism Main Notions Column Systems Pf  p bal 17370f5f1376
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf  p bal 17370f5f1376 construction uses the P2 M Formalism Main Notions Column Systems Pf  p bal 17370f5f1376 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Imports.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Imports.lean#L44-L54

import Definitions.hex_d4.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LevOfSymVar
import Definitions.hex_8d.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Imports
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
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf__p_bal_17370f5f1376 : Balanced X.m (X.seg C0 CE1 CE2 j) (ωp C0 CE1 CE2 X j) (ωpL X j) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«ωp_bal» := P2M_Formalism_MainNotions_ColumnSystems_Pf__p_bal_17370f5f1376
