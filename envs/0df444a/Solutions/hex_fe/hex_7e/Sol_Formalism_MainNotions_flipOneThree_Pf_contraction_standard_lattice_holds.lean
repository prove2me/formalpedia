-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.contraction_standard_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:21.055361+00:00
-- url     : https://prove2.me/submissions/01d15132-7211-4644-9b48-322dbc366ef1

import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_47.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TauP
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
import Theorems.hex_21.hex_93.Thm_Formalism_MainNotions_flipOneThree_Pf_qPh_proved
import Theorems.hex_43.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_contraction_of_pairing_GL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hCO : CartanOnto) : ContractionStandardLattice :=
  contraction_of_pairing_GL qPh_proved hCO
end Formalism.MainNotions.flipOneThree.Pf
