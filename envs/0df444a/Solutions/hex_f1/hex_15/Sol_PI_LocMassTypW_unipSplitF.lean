-- Prove2me | solution 1 for PI.LocMassTypW.unipSplitF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:40:54.307689+00:00
-- url     : https://prove2.me/submissions/03668eeb-3d8f-4453-8835-8e14d9588577

import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
import Theorems.hex_23.hex_12.Thm_PI_LocMassTypW_gram_matrix_unitary_invariance
import Theorems.hex_14.hex_cc.Thm_PI_LocMassTypW_unipSplitF_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix WGramP
open scoped TensorProduct
namespace PI.LocMassTypW
theorem _root_.solution (hS : SplitR) (hLs : LatStd) : UnipSplitF :=
  unipSplitF_of gram_matrix_unitary_invariance hS hLs
end PI.LocMassTypW
