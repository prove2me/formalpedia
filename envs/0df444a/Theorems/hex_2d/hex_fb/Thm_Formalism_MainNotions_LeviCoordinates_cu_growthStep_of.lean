-- Prove2me | Theorems.hex_2d.hex_fb.Thm_Formalism_MainNotions_LeviCoordinates_cu_growthStep_of
-- name    : Formalism.MainNotions.LeviCoordinates.cu_growthStep_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:20:09.558176+00:00
-- url     : https://prove2.me/theorems/2dfb1875-9cb1-561e-b7fc-5fe5c6160206
-- title:
--   Levi Coordinates: cu growth Step of
-- statement:
--   The Levi Coordinates construction uses the cu growth Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L379-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L379-L440

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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

theorem Formalism.MainNotions.LeviCoordinates.cu_growthStep_of (X : CData) (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (h1 : X.GapAboveThreeHalvesPower) (hE : X.LowProj)
    (hr : ∀ v, 1 ≤ q0At X.I v → 16 * (2 * (X.I.n : ℝ) ^ 2) * Real.sqrt (2 * (q0At X.I v : ℝ)) ≤ X.h)
    (hn : 1 ≤ X.I.n) (hS : cu.SizeStep X) (hN : cu.NullStep X) (hK : X.KernelDiag) (hF : cu.FinStep X) :
    cu.GrowthStep X := by sorry
