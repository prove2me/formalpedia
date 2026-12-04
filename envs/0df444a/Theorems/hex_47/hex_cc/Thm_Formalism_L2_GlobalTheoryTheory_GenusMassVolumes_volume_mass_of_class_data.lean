-- Prove2me | Theorems.hex_47.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_class_data
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_of_class_data
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:55:52.266247+00:00
-- url     : https://prove2.me/theorems/47cc4351-7e48-5b4b-8496-cf9214c60ec3
-- title:
--   Genus Mass Volumes: volume mass of class data
-- statement:
--   The Genus Mass Volumes construction uses the volume mass of class data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/DiscreteSeriesOfFormalDegree.lean#L145-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/DiscreteSeriesOfFormalDegree.lean#L145-L169

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_dd.hex_83.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MassUpperBoundClosed
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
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

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_of_class_data (D : D7) (n : ℕ) (hT : VolTie D) (hG : GenusMassAt D n) (hF : ClassFinAt D n)
    (hM : ClassMassAt D n) : volumeAtLevelZero D n := by sorry
