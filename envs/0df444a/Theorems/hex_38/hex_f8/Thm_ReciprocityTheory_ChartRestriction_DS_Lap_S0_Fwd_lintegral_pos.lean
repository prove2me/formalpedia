-- Prove2me | Theorems.hex_38.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fwd_lintegral_pos
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.lintegral_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:42:06.148134+00:00
-- url     : https://prove2.me/theorems/38f884a9-e0ef-517f-80bb-85ce4ab61368
-- title:
--   Fwd: lintegral pos
-- statement:
--   The Fwd construction uses the lintegral pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean#L55-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean#L55-L77

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.lintegral_pos (k r : ℕ) (Vp : Type) [NormedAddCommGroup Vp] (μG : Measure (Mt k r))
    (W : Mat k r → Vp) (hG : Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG)
    (hopen : ∀ U : Set (Mt k r), IsOpen U → (∃ y ∈ U, Matrix.of y ∈ UH (Hpk k r)) → 0 < μG U)
    (hW : ContinuousOn (fun y : Mt k r => W (Matrix.of y)) {y | Matrix.of y ∈ UH (Hpk k r)})
    (hne : ∃ y ∈ UH (Hpk k r), W y ≠ 0) :
    0 < ∫⁻ y, Set.indicator {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)}
      (fun y => (‖W (Matrix.of y)‖₊ : ℝ≥0∞) ^ 2) y ∂μG := by sorry
