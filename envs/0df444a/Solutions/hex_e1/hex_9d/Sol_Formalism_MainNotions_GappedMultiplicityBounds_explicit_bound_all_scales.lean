-- Prove2me | solution 1 for Formalism.MainNotions.GappedMultiplicityBounds.explicit_bound_all_scales
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:00:10.571424+00:00
-- url     : https://prove2.me/submissions/49870d9c-f6ef-4c80-9062-16ece016d67f

import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
import Theorems.hex_22.hex_a7.Thm_Formalism_MainNotions_GappedMultiplicityBounds_theorem_three_of_weyl_gapped_multiplicity
import Theorems.hex_d0.hex_0d.Thm_Formalism_MainNotions_BesselDiscreteSeries_lowest_K_type_mult_one_of_gaps
import Theorems.hex_88.hex_1f.Thm_weylForK_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.GappedMultiplicityBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice PI.UnitaryGroupMassFormula.HCFdegRGap
namespace Formalism.MainNotions.GappedMultiplicityBounds
theorem _root_.solution : Formalism.MainNotions.RT.DiscreteSeriesDegreeBoundsAllScales :=
  theorem_three_of_weyl_gapped_multiplicity weylForK_closed Formalism.MainNotions.BesselDiscreteSeries.lowest_K_type_mult_one_of_gaps
end Formalism.MainNotions.GappedMultiplicityBounds
