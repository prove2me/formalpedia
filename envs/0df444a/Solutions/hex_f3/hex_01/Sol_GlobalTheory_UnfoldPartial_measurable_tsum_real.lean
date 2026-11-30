-- Prove2me | solution 1 for GlobalTheory.UnfoldPartial.measurable_tsum_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:14:44.3953+00:00
-- url     : https://prove2.me/submissions/0863bf6e-2fc9-460a-bec6-7b3287fd73ab

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableTsumComplex
import Theorems.hex_f4.hex_57.Thm_GlobalTheory_UnfoldPartial_measurable_tsum_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnfoldPartial
open Filter Set GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.DefDoubling
open scoped ENNReal
namespace GlobalTheory.UnfoldPartial
theorem _root_.solution {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {p : ι → X → ℝ} (hc : ∀ i, Continuous (p i)) (hs : ∀ x, Summable fun i => |p i x|) :
    Measurable fun x => ∑' i, p i x := by
  have s1 : ∀ x, Summable fun i => max (p i x) 0 := fun x =>
    (hs x).of_nonneg_of_le (fun i => le_max_right _ _) fun i => max_le (le_abs_self _) (abs_nonneg _)
  have s2 : ∀ x, Summable fun i => max (-p i x) 0 := fun x =>
    (hs x).of_nonneg_of_le (fun i => le_max_right _ _) fun i => max_le (neg_le_abs _) (abs_nonneg _)
  have e : (fun x => ∑' i, p i x) = fun x => ∑' i, max (p i x) 0 - ∑' i, max (-p i x) 0 := funext fun x => by
    rw [← (s1 x).tsum_sub (s2 x)]
    exact tsum_congr fun i => (max_zero_sub_max_neg_zero_eq_self _).symm
  rw [e]
  exact (measurable_tsum_nonneg (fun i => (hc i).max continuous_const) (fun i x => le_max_right _ _) s1).sub
    (measurable_tsum_nonneg (fun i => (hc i).neg.max continuous_const) (fun i x => le_max_right _ _) s2)
end GlobalTheory.UnfoldPartial
