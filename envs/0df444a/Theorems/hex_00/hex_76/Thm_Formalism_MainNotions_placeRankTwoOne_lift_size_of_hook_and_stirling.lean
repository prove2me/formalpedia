-- Prove2me | Theorems.hex_00.hex_76.Thm_Formalism_MainNotions_placeRankTwoOne_lift_size_of_hook_and_stirling
-- name    : Formalism.MainNotions.placeRankTwoOne.lift_size_of_hook_and_stirling
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:14:20.196124+00:00
-- url     : https://prove2.me/theorems/0076fbd6-9b6c-543c-900e-271b2ba3381b
-- title:
--   place Rank Two One: lift size of hook and stirling
-- statement:
--   The place Rank Two One construction uses the lift size of hook and stirling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PlaceRankTwoOne.lean#L297-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PlaceRankTwoOne.lean#L297-L309

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : Loc D X)

theorem Formalism.MainNotions.placeRankTwoOne.lift_size_of_hook_and_stirling {D : D7} {large₂ : SizeData₂ D} {C C' : ℝ} (h : LiftSizeWithHook D large₂ C) (h2 : HookStirlingBound D large₂ C') :
    LiftSizeAtEmbedding D large₂ (C + C') := by sorry
