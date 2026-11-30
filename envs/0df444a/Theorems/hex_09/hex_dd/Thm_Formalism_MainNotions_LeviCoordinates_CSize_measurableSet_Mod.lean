-- Prove2me | Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_CSize_measurableSet_Mod
-- name    : Formalism.MainNotions.LeviCoordinates.CSize.measurableSet_Mod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:46:16.043347+00:00
-- url     : https://prove2.me/theorems/09dd4093-acda-489b-8437-d2d0138f64bd
-- title:
--   CSize: measurable Set Mod
-- statement:
--   The CSize construction uses the measurable Set Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CNDefs.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CNDefs.lean#L34-L35

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_75.hex_22.Def_Formalism_FlagUnipotentLattices_FlagUnipotentLatticeOfRel
import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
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

theorem Formalism.MainNotions.LeviCoordinates.CSize.measurableSet_Mod {X : CData} (S : CSize X) (h : S.Strata) (C₁ : ℝ) : MeasurableSet (S.Mod C₁) := by sorry
