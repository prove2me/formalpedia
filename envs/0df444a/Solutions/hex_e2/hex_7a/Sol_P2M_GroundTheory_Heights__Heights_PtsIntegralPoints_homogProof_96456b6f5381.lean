-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsIntegralPoints_homogProof_96456b6f5381
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:21:30.48416+00:00
-- url     : https://prove2.me/submissions/b15e9d42-c4ac-4aa3-86f2-31ded49a2efe

import Mathlib
import Definitions.hex_24.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightPtsIntegralPoints
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Theorems.hex_d0.hex_25.Thm_P2M_GroundTheory_Heights__Heights_PtsIntegralPoints_ptsIntegralAt_eq_c05886725c9e
import Theorems.hex_4a.hex_37.Thm_P2M_GroundTheory_Heights__Heights_PtsIntegralPoints_exists_isGoodProj_972436e4655c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G MeasureTheory
open GroundTheory.Heights₂.Heights.PtsIntegralPoints
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.PtsIntegralPoints
theorem _root_.solution : HomogStatement := by
  intro K _ _ ι _ P g hP hfin hg
  have hex : ∃ Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (0 + 1) → ℂ), Geo.IsGoodProj P Ψ :=
    exists_isGoodProj P hfin
  rw [Geo.ptsIntegral, dif_pos hex]
  exact ptsIntegralAt_eq P hP g hg _ hex.choose_spec
end GroundTheory.Heights₂.Heights.PtsIntegralPoints
