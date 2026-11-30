-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isClosed_projImage_37daf6badda4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:14:12.746269+00:00
-- url     : https://prove2.me/submissions/7dc56915-0a0a-4879-a644-dc93423ca187

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Theorems.hex_3e.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_contDiffOn_proj_fbd25445a038
import Theorems.hex_c4.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_isCompact_unitPts_9fc409dfb810
import Theorems.hex_7f.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proj_image_eq_e35e641c6cb1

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
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
theorem _root_.solution {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) :
    IsClosed (proj '' mcPts P) := by
  rw [proj_image_eq hP]
  refine ((isCompact_unitPts P).image_of_continuousOn ?_).isClosed
  exact contDiffOn_proj.continuousOn.mono fun z hz => hz.1.1
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermExtend
