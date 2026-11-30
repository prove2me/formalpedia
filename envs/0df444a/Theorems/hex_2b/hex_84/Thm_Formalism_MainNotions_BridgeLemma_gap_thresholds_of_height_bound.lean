-- Prove2me | Theorems.hex_2b.hex_84.Thm_Formalism_MainNotions_BridgeLemma_gap_thresholds_of_height_bound
-- name    : Formalism.MainNotions.BridgeLemma.gap_thresholds_of_height_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:03:57.753066+00:00
-- url     : https://prove2.me/theorems/2b84fc45-abd8-42e7-8887-0595b94e6172
-- title:
--   Bridge Lemma: gap thresholds of height bound
-- statement:
--   The Bridge Lemma construction uses the gap thresholds of height bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L339-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L339-L362

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf

theorem Formalism.MainNotions.BridgeLemma.gap_thresholds_of_height_bound {Cb Ch : ℝ}
    (hH : ∀ (n q f : ℕ) (b rd h : ℝ), 1 ≤ n → 1 ≤ f → q ^ 2 ≤ n → 2 ≤ b → 1 ≤ rd →
      Ch * (n : ℝ) ^ 19 * (f : ℝ) ^ 5 * Real.log (b * rd) ≤ h →
      120 * (n : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 2) ≤ h ∧ Cb * (n : ℝ) ^ 2 * Real.sqrt q ≤ h ∧ 32 * (n : ℝ) * q < h)
    (X : CData) {n₀ : ℕ} {A C cb : ℝ} (h1 : 1 ≤ n₀) (hC : Ch ≤ C) (hX : X.HypC n₀ A C cb) :
    X.GapAboveThreeHalvesPower ∧ X.GapAboveSquareRootThreshold Cb := by sorry
