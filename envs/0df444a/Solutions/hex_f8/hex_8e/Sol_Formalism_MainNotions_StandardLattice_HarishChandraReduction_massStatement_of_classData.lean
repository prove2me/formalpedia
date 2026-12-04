-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.massStatement_of_classData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:11:49.335756+00:00
-- url     : https://prove2.me/submissions/a5e8cf5c-8ae9-4ce0-8134-ff202ee2a90b

import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Theorems.hex_bb.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_standardLattice_aux2b
import Theorems.hex_97.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_theorem_two_of_volume_ratio
import Theorems.hex_34.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_items
import Theorems.hex_7e.hex_ab.Thm_Formalism_MainNotions_StandardLattice_massIdentity_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.StandardLattice.HarishChandraReduction
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.MainNotions.StandardLattice.HarishChandraReduction
theorem _root_.solution (D : D7) (hT : VolTie D) (hV : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.VolRatioTrue D)
    (hI0 : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt D 0) (hI1 : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt D 1)
    (hI2 : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt D 2) : VolumeMass D :=
  ⟨Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.theorem_two_of_volume_ratio D hV hT, Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_mass_of_items D hT hV hI0 hI1 hI2,
    Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.standardLattice_aux2b D, massIdentity_holds D⟩
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
