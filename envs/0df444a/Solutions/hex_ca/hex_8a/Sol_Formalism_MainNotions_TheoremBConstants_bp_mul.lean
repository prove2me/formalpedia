-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.bp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:01:21.595012+00:00
-- url     : https://prove2.me/submissions/b0ea87af-21a3-463a-872e-d9257c092585

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
variable {b : ℝ}
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (hb : 0 < b) {a c x y : ℝ} (ha : a ≤ b ^ x) (hc : c ≤ b ^ y) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) :
    a * c ≤ b ^ (x + y) := by
  rw [Real.rpow_add hb]
  exact mul_le_mul ha hc hc0 (ha0.trans ha)
end Formalism.MainNotions.TheoremBConstants
