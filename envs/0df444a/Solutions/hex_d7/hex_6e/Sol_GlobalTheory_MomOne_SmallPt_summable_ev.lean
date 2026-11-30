-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallPt.summable_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:04:10.890869+00:00
-- url     : https://prove2.me/submissions/ca320fb4-ba25-4767-aa81-02885c6c4457

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallPt
theorem _root_.solution {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) {a : ℂ_[q]} (ha : ‖a‖ < 1) :
    Summable fun n => coeff n f * a ^ n := by
  have hf' : ∀ n, ‖coeff n f‖ ≤ 1 := hf
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  apply squeeze_zero_norm (a := fun n => ‖a‖ ^ n)
  · intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hf' n)
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha
end GlobalTheory.MomOne.SmallPt
