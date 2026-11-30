-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.eigAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:52.435441+00:00
-- url     : https://prove2.me/submissions/af50106d-e2c6-4b89-a700-001ba13730eb

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TopOddNeEnd
import Theorems.hex_ef.hex_38.Thm_Formalism_MainNotions_ColumnSystems_Pf_eig_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : EigAt := by
  intro O _ _ σ T q u μ
  unfold gOp gEv
  rw [coeff_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [coeff_smul, eig_one, Algebra.smul_def, map_mul, map_natCast]
  ring
end Formalism.MainNotions.ColumnSystems.Pf
