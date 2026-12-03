-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_semipos_ad9b177cb184
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:15:11.089005+00:00
-- url     : https://prove2.me/submissions/a3fca51b-e2f2-4d7c-95d1-8927c0672adc

import Mathlib
import Definitions.hex_15.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallCountBound
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_63.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_52.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallCountBound
import Theorems.hex_6a.hex_05.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsH_semipos_a3495f5c5638
import Theorems.hex_49.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_constShift_d656a3f6555d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
  Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
theorem _root_.solution (P : Ideal (MRing ι)) (C : ℝ) : IsSemipositiveRel ⊥ P (fsScaled ι C) :=
  Mono.semipos_constShift (fsH_semipos P) (-Real.log C)
end GroundTheory.Heights₂.Heights.ForSecondHalf
