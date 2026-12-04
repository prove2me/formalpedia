-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.lowest_K_type_dimension_of_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:18:33.37286+00:00
-- url     : https://prove2.me/submissions/69c8e76e-f688-4c3e-8519-2d510e8c61ef

import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_63.hex_57.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForK
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Theorems.hex_64.hex_2f.Thm_Formalism_MainNotions_StandardLattice_weylForK_holds
import Theorems.hex_1a.hex_e9.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_lowest_K_type_count_of_weyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hM : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) : FamilyMassLastLine D :=
  Formalism.MainNotions.DiscreteSeriesWeylDimension.lowest_K_type_count_of_weyl D weylForK_holds hM
end Formalism.MainNotions.StandardLattice
