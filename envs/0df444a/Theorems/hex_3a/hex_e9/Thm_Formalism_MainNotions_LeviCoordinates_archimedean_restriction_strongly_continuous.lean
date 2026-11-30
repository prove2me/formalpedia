-- Prove2me | Theorems.hex_3a.hex_e9.Thm_Formalism_MainNotions_LeviCoordinates_archimedean_restriction_strongly_continuous
-- name    : Formalism.MainNotions.LeviCoordinates.archimedean_restriction_strongly_continuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:19.324154+00:00
-- url     : https://prove2.me/theorems/3ae9c3e7-f5e1-58a7-8fe0-d16eccc94007
-- title:
--   Levi Coordinates: archimedean restriction strongly continuous
-- statement:
--   The Levi Coordinates construction uses the archimedean restriction strongly continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ArchimedeanRestrictionStronglyContinuous.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ArchimedeanRestrictionStronglyContinuous.lean#L14-L25

import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
import Definitions.hex_5a.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrcTendstoVec
import Definitions.hex_66.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ArchimedeanRestrictionStronglyContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.archimedean_restriction_strongly_continuous (X : CData) (hd : RegData X) (hu : UnimodA X) : RepInf X := by sorry
