-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_final_step_88b052526b85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:07:04.219945+00:00
-- url     : https://prove2.me/submissions/e189b518-d39e-44c1-9620-54da469392f8

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_25.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersectionInt
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_80.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantsRegular
import Definitions.hex_6a.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsFormOfMemChartRingZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
theorem _root_.solution {X N nw r s t η C : ℝ} {n : ℕ} (hX : X ≤ N * nw * (Real.exp (n * (t + η / 2)) * r))
    (hnw : nw ≤ Real.exp (n * (s - t) + C)) (hlog : Real.log N + C ≤ n * (η / 2)) (hr : 0 ≤ r)
    (hN : 0 < N) : X / Real.exp s ^ n ≤ Real.exp (n * η) * r := by
  have hE : N * Real.exp (n * (s - t) + C) * Real.exp (n * (t + η / 2)) ≤ Real.exp (n * η) * Real.exp (n * s) := by
    rw [← Real.exp_log hN, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : X ≤ Real.exp (n * η) * Real.exp (n * s) * r := by
    calc X ≤ N * nw * (Real.exp (n * (t + η / 2)) * r) := hX
      _ ≤ N * Real.exp (n * (s - t) + C) * (Real.exp (n * (t + η / 2)) * r) := by gcongr
      _ = N * Real.exp (n * (s - t) + C) * Real.exp (n * (t + η / 2)) * r := by ring
      _ ≤ Real.exp (n * η) * Real.exp (n * s) * r := by gcongr
  rw [← Real.exp_nat_mul, div_le_iff₀ (Real.exp_pos _)]
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
