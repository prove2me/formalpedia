-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.totalContraction_mul_totalWedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:30:26.304725+00:00
-- url     : https://prove2.me/submissions/53cce645-4d75-4105-bcc6-093defecc07d

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_67.hex_88.Thm_Formalism_MainNotions_LemmaBAlt_total_contraction_wedge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (u v : Fin n → P) : totalContraction u * totalWedge v = (∑ m, u m * v m) • 1 - totalWedge v * totalContraction u := by
  have e : totalWedge v = ∑ m, v m • exteriorWedge P m := rfl
  rw [e, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_smul_comm, total_contraction_wedge, smul_sub, smul_smul, smul_mul_assoc, mul_comm (v m)]
end Formalism.MainNotions.LemmaBAlt
