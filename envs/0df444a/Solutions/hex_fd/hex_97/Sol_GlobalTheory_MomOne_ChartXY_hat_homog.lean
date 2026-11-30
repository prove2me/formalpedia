-- Prove2me | solution 1 for GlobalTheory.MomOne.ChartXY.hat_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:06:14.661158+00:00
-- url     : https://prove2.me/submissions/1a04f4ee-100f-4a34-9108-6d036d8bafef

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Theorems.hex_c5.hex_6c.Thm_GlobalTheory_MomOne_ChartXY_hat_mul
import Theorems.hex_63.hex_de.Thm_GlobalTheory_MomOne_ChartXY_hat_const
import Theorems.hex_7b.hex_19.Thm_GlobalTheory_MomOne_ChartXY_hat_pow
import Theorems.hex_4c.hex_bb.Thm_GlobalTheory_MomOne_ChartXY_hat_sum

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChartXY
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ChartXY
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {ℓ : ℂ_[q]⟦X⟧} (hℓ : constantCoeff ℓ = 0) (D : Polynomial ℂ) (j : ℕ)
    {u w : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hw : AnalyticAt ℂ w 0) {v ys : ℂ_[q]⟦X⟧}
    (hU : hat ι ℓ u = X * v) (hW : hat ι ℓ w * ys = X ^ 3) :
    hat ι ℓ (homog D j u w) * ys ^ j =
      X ^ j * ∑ i ∈ Finset.range (j + 1), C (ι (D.coeff i)) * X ^ (2 * (j - i)) * (v * ys) ^ i := by
  have := hat_sum ι hℓ (Finset.range (j + 1)) (F := fun i z => D.coeff i * (u z ^ i * w z ^ (j - i)))
    (fun i => by fun_prop)
  unfold homog
  rw [this, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [hat_mul ι hℓ (F := fun _ => D.coeff i) (G := fun z => u z ^ i * w z ^ (i + m - i)) (by fun_prop) (by fun_prop),
    hat_mul ι hℓ (F := fun z => u z ^ i) (G := fun z => w z ^ (i + m - i)) (by fun_prop) (by fun_prop),
    hat_pow ι hℓ hu, hat_pow ι hℓ hw, hat_const ι hℓ, hU, Nat.add_sub_cancel_left]
  calc _ = C (ι (D.coeff i)) * X ^ i * (v * ys) ^ i * (hat ι ℓ w * ys) ^ m := by ring
    _ = _ := by rw [hW]; ring
end GlobalTheory.MomOne.ChartXY
