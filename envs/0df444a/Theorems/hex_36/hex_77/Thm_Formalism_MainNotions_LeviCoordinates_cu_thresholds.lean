-- Prove2me | Theorems.hex_36.hex_77.Thm_Formalism_MainNotions_LeviCoordinates_cu_thresholds
-- name    : Formalism.MainNotions.LeviCoordinates.cu_thresholds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:20:22.384372+00:00
-- url     : https://prove2.me/theorems/36775f8c-4875-5108-8412-75ce56009d6e
-- title:
--   Levi Coordinates: cu thresholds
-- statement:
--   The Levi Coordinates construction uses the cu thresholds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L212-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L212-L228

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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
attribute [instance] cu_NObj.sN cu_NObj.sNf

theorem Formalism.MainNotions.LeviCoordinates.cu_thresholds (X : CData) {C : ℝ} (hC : 46 ≤ C) (h2 : X.GapAboveSquareRootThreshold C) (v : InfinitePlace X.I.F)
    (hq : 1 ≤ q0At X.I v) :
    2 * (X.I.n : ℝ) * Real.sqrt (2 * (q0At X.I v : ℝ)) + 2 * (X.I.n : ℝ) ^ 2 <
        X.h / 8 / Real.sqrt (2 * (q0At X.I v : ℝ)) ∧
      16 * (2 * (X.I.n : ℝ) ^ 2) * Real.sqrt (2 * (q0At X.I v : ℝ)) ≤ X.h ∧
      16 * (X.I.n : ℝ) * (q0At X.I v : ℝ) ^ ((3 : ℝ) / 2) < X.h := by sorry
