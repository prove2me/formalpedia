-- Prove2me | solution 1 for GlobalTheory.UnfoldPartial.measurable_tsum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:13.467403+00:00
-- url     : https://prove2.me/submissions/a89a532e-5545-43d7-8cc0-6161a1ebda06

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableTsumComplex
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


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
    {p : ι → X → ℝ} (hc : ∀ i, Continuous (p i)) (h0 : ∀ i x, 0 ≤ p i x)
    (hs : ∀ x, Summable fun i => p i x) : Measurable fun x => ∑' i, p i x := by
  have hE : Measurable fun x => ∑' i, ENNReal.ofReal (p i x) :=
    (lowerSemicontinuous_tsum fun i => (ENNReal.continuous_ofReal.comp (hc i)).lowerSemicontinuous).measurable
  have e : (fun x => ∑' i, p i x) = fun x => (∑' i, ENNReal.ofReal (p i x)).toReal := funext fun x => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => h0 i x) (hs x),
      ENNReal.toReal_ofReal (tsum_nonneg fun i => h0 i x)]
  rw [e]; exact hE.ennreal_toReal
end GlobalTheory.UnfoldPartial
