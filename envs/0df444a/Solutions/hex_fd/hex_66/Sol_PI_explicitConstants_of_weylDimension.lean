-- Prove2me | solution 1 for PI.explicitConstants_of_weylDimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:03:32.275908+00:00
-- url     : https://prove2.me/submissions/d7052662-b5cf-4ad5-9802-f3403de47cd4

import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
import Definitions.hex_84.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionBoundOfGapUniform
import Definitions.hex_82.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionFamilyOfWeylMultiplicity
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Theorems.hex_09.hex_ac.Thm_PI_hc_degree_gap
import Theorems.hex_4f.hex_89.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_dimension_bound_of_gap_uniform


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI
namespace PI
theorem _root_.solution (hW : Formalism.MainNotions.DiscreteSeriesWeylDimension.WeylForK) (hL : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) : Formalism.MainNotions.RT.DiscreteSeriesDegreeBoundsAllScales :=
  PI.UnitaryGroupMassFormula.HCFdegRGap.dimension_bound_of_gap_uniform hc_degree_gap hW hL
end PI
