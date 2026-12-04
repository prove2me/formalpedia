-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.discrete_series_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:05:01.635302+00:00
-- url     : https://prove2.me/submissions/b49b4cd1-11cd-4e74-bd30-835456884bf9

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_dd.hex_83.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MassUpperBoundClosed
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Theorems.hex_1a.hex_e9.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_lowest_K_type_count_of_weyl
import Theorems.hex_87.hex_91.Thm_Formalism_MainNotions_RT_dsigExT_of
import Theorems.hex_fd.hex_78.Thm_Formalism_MainNotions_RT_theorem_three_under_scale_of_degree
import Theorems.hex_8e.hex_1e.Thm_Formalism_MainNotions_StandardLattice_theorem_three_sigma_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (hc : cdScaleTie D) (hd : dsigTie D) (hHC : HCFormalDegree D)
    (hW : Formalism.MainNotions.DiscreteSeriesWeylDimension.WeylForK) (hL : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne)
    (hE : Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExists) : Formalism.MainNotions.StandardLattice.SigmaDegreeTwoSidedBoundOfGap D :=
  Formalism.MainNotions.StandardLattice.theorem_three_sigma_holds D (Formalism.MainNotions.RT.theorem_three_under_scale_of_degree D hHC hW hL hc)
    (Formalism.MainNotions.DiscreteSeriesWeylDimension.lowest_K_type_count_of_weyl D hW hL) (Formalism.MainNotions.RT.dsigExT_of D hE hd)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
