-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_NbarChartSemipos_proof_b7b3facf43cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:44:29.101277+00:00
-- url     : https://prove2.me/submissions/22428054-775a-4522-a4ee-d78839f77143

import Mathlib
import Definitions.hex_8a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarSmooth
import Definitions.hex_5d.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartMargin
import Definitions.hex_b4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarChartSemipos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace NbarChartSemipos
theorem _root_.solution (hS : NbarSmooth.Statement) (hL : NbarLeviChart.Statement)
    (hA : APrimeChartMargin.Statement) : NbarChartSemipos.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X
  obtain ⟨c, hc, hAc⟩ := hA II Ψ K ι Ω E D O Lt X
  refine ⟨c, hc, fun B p q t δ hs hl hqp => ⟨hS II Ψ K ι Ω E D O Lt X B p q t hs, fun z hz w hw => ?_⟩⟩
  obtain ⟨k, hk⟩ := X.S.R.cover (X.M.proj z)
  have hk' : X.M.proj z ∈ X.S.R.mid k := X.S.R.inner_subset_mid k hk
  obtain ⟨v, hv, heq⟩ := hL II Ψ K ι Ω E D O Lt X B p q t hs z hz w hw k hk'
  have h1 := hl k _ hk' v
  have h2 := hAc z hz w k hk' v hv
  show 0 ≤ levi _ z w
  rw [heq]
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hv2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 hq, mul_le_mul_of_nonneg_left h2 hp,
    mul_le_mul_of_nonneg_right hqp hv2]
end NbarChartSemipos
end GroundTheory.Heights₂.Heights.LowerBoundFree
