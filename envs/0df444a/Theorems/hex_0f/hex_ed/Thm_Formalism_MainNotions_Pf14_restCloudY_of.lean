-- Prove2me | Theorems.hex_0f.hex_ed.Thm_Formalism_MainNotions_Pf14_restCloudY_of
-- name    : Formalism.MainNotions.Pf14.restCloudY_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:48:00.514754+00:00
-- url     : https://prove2.me/theorems/0fed4bec-2dc2-4a85-86d2-eb1dcc71848a
-- title:
--   Pf14: rest Cloud Y of
-- statement:
--   The Pf14 construction uses the rest Cloud Y of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SourcePrimitiveIntegrality.lean#L203-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SourcePrimitiveIntegrality.lean#L203-L231

import Definitions.hex_9c.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RestCloudXOfY
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Definitions.hex_c9.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SourcePrimitiveIntegrality
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det)
open Formalism.L2.G.Model (thF)

theorem Formalism.MainNotions.Pf14.restCloudY_of (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (h6a : SourcePrimitiveIntegrality D CLa Ck Crk Cdeg) (h6b : RemainingInputsAfter D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) :
    RestCloudY D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 := by sorry
