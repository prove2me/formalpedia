-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_chart_pow_mem_52baad9a7192
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:32:57.858651+00:00
-- url     : https://prove2.me/submissions/970a39bc-289b-460e-a95d-a92439174027

import Mathlib
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
import Theorems.hex_ce.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_sum_chart_9d2c45c31ea4
import Theorems.hex_3a.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_prod_chart_32b1ddb66ec2
import Theorems.hex_1b.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_monomial_mem_relSecM_272362b0a152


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
theorem _root_.solution (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (N : ℕ) :
    (∏ k, y ⟨k, c k⟩) ^ N ∈ relSecM R y (fun _ => N) := by
  classical
  rw [← prod_chart]
  exact monomial_mem_relSecM R y _ fun k => sum_chart c N k
end GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
