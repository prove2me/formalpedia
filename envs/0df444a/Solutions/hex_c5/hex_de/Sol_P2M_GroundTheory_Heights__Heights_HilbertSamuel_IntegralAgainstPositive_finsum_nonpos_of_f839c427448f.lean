-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_finsum_nonpos_of_f839c427448f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:26:11.139074+00:00
-- url     : https://prove2.me/submissions/f1b09021-a8bb-4fae-8be2-e7761af73e10

import Mathlib
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralAgainstPositive
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralAgainstPositive
theorem _root_.solution {α : Sort*} {f : α → ℝ} (h : ∀ x, f x ≤ 0) : ∑ᶠ x, f x ≤ 0 := by
  have h0 : 0 ≤ ∑ᶠ x, -f x := finsum_nonneg fun x => neg_nonneg.2 (h x)
  rw [finsum_neg_distrib] at h0
  exact neg_nonneg.1 h0
end GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralAgainstPositive
