-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuHomDensityNonneg_proof_5b356a5204f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:39.476161+00:00
-- url     : https://prove2.me/submissions/e8d78d10-8613-4e04-93b4-d873fde29df8

import Mathlib
import Definitions.hex_15.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomDensityNonneg
import Definitions.hex_e6.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuSheetLeviNonneg
import Definitions.hex_f2.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ComplexHessianTransposeIsHermitian
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuHomDensityNonneg
import Theorems.hex_10.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_const_nonneg_1256e4b12cd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace MuHomDensityNonneg
theorem _root_.solution (h : MuSheetLeviNonneg.Statement) : MuHomDensityNonneg.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X Q hQ
  filter_upwards [h II Ψ K ι Ω E D O Lt X Q hQ] with y hy w
  unfold sheetDensity
  split_ifs with hγ
  · obtain ⟨h2, hL⟩ := hy w _ hγ.choose_spec
    rw [one_mul]
    exact maDensity_const_nonneg h2 hL
  · exact le_rfl
end MuHomDensityNonneg
end GroundTheory.Heights₂.Heights.LowerBoundFree
