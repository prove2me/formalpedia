-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.alf_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:59:26.065305+00:00
-- url     : https://prove2.me/submissions/fd828322-28b7-4fdf-96b5-018ba2daf5f8

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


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
variable (D : D7)
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (Rd : ℝ) (hRd1 : 1 ≤ Rd) (hRd : D.host.rdE ≤ Rd) (i : ℕ) (hi : i ≤ D.R.rS) :
    (alf D i)⁻¹ ≤ Rd ^ D.R.rS := by
  have hrd := rdE_pos D
  have e : (alf D i)⁻¹ = D.host.rdE ^ (D.R.rS - i) := by
    unfold alf
    rw [_root_.zpow_neg, inv_inv, ← zpow_natCast]
    congr 1
    omega
  rw [e]
  exact (pow_le_pow_left₀ hrd.le hRd _).trans (pow_le_pow_right₀ hRd1 (Nat.sub_le _ _))
end Formalism.MainNotions.TheoremBConstants
