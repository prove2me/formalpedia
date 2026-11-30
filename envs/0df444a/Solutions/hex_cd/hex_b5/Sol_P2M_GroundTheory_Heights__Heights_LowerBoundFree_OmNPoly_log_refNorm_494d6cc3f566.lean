-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_log_refNorm_494d6cc3f566
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:53:44.511549+00:00
-- url     : https://prove2.me/submissions/8ca58a72-ceaf-47f8-a44d-526206906cc5

import Mathlib
import Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
import Definitions.hex_43.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNVbInt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
import Theorems.hex_57.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OmNPoly_sum_sq_pos_243dc66ffc40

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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology PtsPencil
open GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
theorem _root_.solution (a : K → ℤ) {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    Real.log (refNorm a z) = ∑ k, (a k : ℝ) / 2 * Real.log (∑ i, ‖z ⟨k, i⟩‖ ^ 2) := by
  unfold refNorm
  rw [Real.log_prod fun k _ => (Real.rpow_pos_of_pos (sum_sq_pos (hz k)) _).ne']
  exact Finset.sum_congr rfl fun k _ => Real.log_rpow (sum_sq_pos (hz k)) _
end GroundTheory.Heights₂.Heights.LowerBoundFree.OmNPoly
