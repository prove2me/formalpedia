-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_exists_gt_of_lt_f335ef322597
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:25:49.402528+00:00
-- url     : https://prove2.me/submissions/4451160a-2834-40e8-9a80-56079529b31d

import Mathlib
import Definitions.hex_9f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_15.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveComplexPoint
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_08.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PPtsIntegralZeroLowerNE
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_eb.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsSmallOfArVolPPos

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LatticeWithoutBigness
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LatticeWithoutBigness
theorem _root_.solution {N e' g T : ℝ} (hN : 0 < N) (h : N * e' * g < T) :
    ∃ e'', e' < e'' ∧ N * e'' * g < T := by
  by_cases hg : g ≤ 0
  · refine ⟨e' + 1, by linarith, ?_⟩
    have h1 : N * (e' + 1) * g = N * e' * g + N * g := by ring
    have h2 : N * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le hg
    linarith
  · push Not at hg
    have hd : 0 < (T - N * e' * g) / (2 * N * g) := div_pos (by linarith) (by positivity)
    refine ⟨e' + (T - N * e' * g) / (2 * N * g), by linarith, ?_⟩
    have h1 : N * (e' + (T - N * e' * g) / (2 * N * g)) * g = N * e' * g + (T - N * e' * g) / 2 := by
      field_simp
    rw [h1]
    linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.LatticeWithoutBigness
