-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.admissible_thm_B1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:04:13.248764+00:00
-- url     : https://prove2.me/submissions/638c5642-e68d-4917-95b8-36d2aa254ece

import Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
import Definitions.hex_77.hex_60.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_WindowBoundOddCases
import Definitions.hex_98.hex_78.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_FiltrationGenericPointCriterion
import Definitions.hex_d2.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleThmB1
import Theorems.hex_e5.hex_7b.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_Top_lemmaA
import Theorems.hex_9b.hex_8d.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_filtration_theorem_one_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.admB3 D :=
  fun n _ M CF => Formalism.InvariantFactorPaths.ColumnFamilies.filtration_theorem_one_of Formalism.InvariantFactorPaths.ColumnFamilies.Top.lemmaA n (br_toC M) (br_cfToC CF)
end Formalism.MainNotions.G.ColumnFamilies
