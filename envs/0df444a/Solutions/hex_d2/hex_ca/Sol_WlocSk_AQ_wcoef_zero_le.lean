-- Prove2me | solution 1 for WlocSk.AQ.wcoef_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:08:05.933571+00:00
-- url     : https://prove2.me/submissions/86d226cc-b3c7-4ffe-8bab-cb127dccb0f3

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_9d.hex_d4.Thm_WlocSk_AQ_opn_nonneg
import Theorems.hex_c0.hex_ae.Thm_WlocSk_AQ_one_le_opn_Hpk_rpow_mul_opn_rpow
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
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
namespace WlocSk.AQ
theorem _root_.solution (w' w : H) (y : Formalism.QuantumDeterminants.Mt k r) :
    wcoef σ w' w 0 y ≤ ENNReal.ofReal (opn (Formalism.QuantumDeterminants.Hpk k r) ^ N1H k r) * wcoef σ w' w (N1H k r) y := by
  unfold wcoef
  by_cases hy : Matrix.of y ∈ Gr k r
  · have hy' : y ∈ {y : Formalism.QuantumDeterminants.Mt k r | Matrix.of y ∈ Gr k r} := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy', Real.rpow_zero, mul_one,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (opn_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := one_le_opn_Hpk_rpow_mul_opn_rpow hy
    have h0 := norm_nonneg (⟪w', σ (Matrix.of y) w⟫_ℂ)
    nlinarith
  · have hy' : y ∉ {y : Formalism.QuantumDeterminants.Mt k r | Matrix.of y ∈ Gr k r} := hy
    rw [Set.indicator_of_notMem hy']
    exact zero_le
end WlocSk.AQ
