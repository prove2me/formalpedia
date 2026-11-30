-- Prove2me | Theorems.hex_32.hex_25.Thm_Formalism_MainNotions_LeviCoordinates_regularRep_measurable_of_finite_volume
-- name    : Formalism.MainNotions.LeviCoordinates.regularRep_measurable_of_finite_volume
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:52:22.974128+00:00
-- url     : https://prove2.me/theorems/32259a86-2ed2-5cf3-9845-1a8e6c042ac4
-- title:
--   Levi Coordinates: regular Rep measurable of finite volume
-- statement:
--   The Levi Coordinates construction uses the regular Rep measurable of finite volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelConditionsIffWithoutRegularRep.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelConditionsIffWithoutRegularRep.lean#L44-L45

import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_83.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrRightOfFinite
import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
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
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.regularRep_measurable_of_finite_volume (X : CData) (hd : RegData X) (hV : X.FinVol) : X.RegRep := by sorry
