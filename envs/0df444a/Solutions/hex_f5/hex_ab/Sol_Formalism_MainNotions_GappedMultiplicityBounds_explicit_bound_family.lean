-- Prove2me | solution 1 for Formalism.MainNotions.GappedMultiplicityBounds.explicit_bound_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:17:44.429543+00:00
-- url     : https://prove2.me/submissions/75976b7d-9be0-40bd-8e93-27532d4f7ec1

import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
import Theorems.hex_82.hex_84.Thm_Formalism_MainNotions_GappedMultiplicityBounds_theorem_three_family_of_gapped_multiplicity
import Theorems.hex_d0.hex_0d.Thm_Formalism_MainNotions_BesselDiscreteSeries_lowest_K_type_mult_one_of_gaps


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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Formalism.MainNotions.flipTwoThree.fam0 Fm Formalism.MainNotions.StandardLattice.SigmaDegreeTwoSidedBoundOfGap :=
  theorem_three_family_of_gapped_multiplicity Fm Formalism.MainNotions.BesselDiscreteSeries.lowest_K_type_mult_one_of_gaps
end Formalism.MainNotions.GappedMultiplicityBounds
