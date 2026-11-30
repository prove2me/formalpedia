-- Prove2me | Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_LeviCoordinates_CSize_nearCount_of_layers
-- name    : Formalism.MainNotions.LeviCoordinates.CSize.nearCount_of_layers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:11.835064+00:00
-- url     : https://prove2.me/theorems/3083d8c4-4712-535b-92cf-63d9db6dfa9c
-- title:
--   CSize: near Count of layers
-- statement:
--   The CSize construction uses the near Count of layers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/NearCountOfLayers.lean#L27-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/NearCountOfLayers.lean#L27-L57

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.CSize.nearCount_of_layers {X : CData} (S : CSize X) {εN δ : ℝ} (hδ : 0 ≤ δ) (h : S.NearLayers εN δ) :
    S.NearCount εN δ := by sorry
