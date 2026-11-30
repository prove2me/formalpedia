-- Prove2me | Theorems.hex_30.hex_2a.Thm_Formalism_MainNotions_LeviCoordinates_cu_absS_le
-- name    : Formalism.MainNotions.LeviCoordinates.cu_absS_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:23:35.089591+00:00
-- url     : https://prove2.me/theorems/302a4822-d90d-5294-9a79-1cc9ad09f640
-- title:
--   Levi Coordinates: cu abs S le
-- statement:
--   The Levi Coordinates construction uses the cu abs S le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L245-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L245-L286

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
open Classical

theorem Formalism.MainNotions.LeviCoordinates.cu_absS_le (X : CData) (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h1 : X.GapAboveThreeHalvesPower)
    (hE : X.LowProj) {q₀ : ℕ} (hq : ∀ v, q0At X.I v = q₀) {Ac B : ℝ} (hAc : 0 ≤ Ac) (hB : 0 < B)
    (hr : 1 ≤ q₀ → 16 * B * Real.sqrt (2 * (q₀ : ℝ)) ≤ X.h) {x : X.I.GA} (hcnt : X.FarCount Ac B {x}) :
    cu_absS X x ≤ ENNReal.ofReal (fdegAll X.I X.σ X.w * (X.e 1).re * (Ac * cu_Kc X B)) := by sorry
