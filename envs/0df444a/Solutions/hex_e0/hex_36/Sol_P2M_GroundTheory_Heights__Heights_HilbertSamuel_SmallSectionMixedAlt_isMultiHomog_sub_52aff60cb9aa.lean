-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_isMultiHomog_sub_52aff60cb9aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T23:19:28.335993+00:00
-- url     : https://prove2.me/submissions/61ab6930-a921-47a9-924c-7a21d9607fcf

import Mathlib
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
theorem _root_.solution {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f - g) a := by
  classical
  intro m hm k
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ f g hm) with h | h
  · exact hf m h k
  · exact hg m h k
end GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
