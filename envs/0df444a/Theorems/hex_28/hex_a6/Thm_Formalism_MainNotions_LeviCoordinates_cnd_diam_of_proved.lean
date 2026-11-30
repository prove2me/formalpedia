-- Prove2me | Theorems.hex_28.hex_a6.Thm_Formalism_MainNotions_LeviCoordinates_cnd_diam_of_proved
-- name    : Formalism.MainNotions.LeviCoordinates.cnd_diam_of_proved
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:47:25.141537+00:00
-- url     : https://prove2.me/theorems/28a619d1-e621-4294-aa5f-ed4bd62c7ac8
-- title:
--   Levi Coordinates: cnd diam of proved
-- statement:
--   The Levi Coordinates construction uses the cnd diam of proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndDiamOfProved.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndDiamOfProved.lean#L23-L42

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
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
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)

theorem Formalism.MainNotions.LeviCoordinates.cnd_diam_of_proved (X : CData) (Cq ρ ρ₀ : ℝ) (hCq : 0 ≤ Cq) (hρ₀ : 0 < ρ₀) (h : cnd_Diam X Cq ρ ρ₀) :
    ρ ≤ (16 * Cq) * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ) * ((X.g : ℝ) * (X.I.n : ℝ) ^ 4 * (X.I.f : ℝ) ^ 2) * X.I.rd * ρ₀ := by sorry
