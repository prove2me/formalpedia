-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.eb_J_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:58:48.570694+00:00
-- url     : https://prove2.me/submissions/66f525e5-6ec4-480f-bc27-433b2104e7fc

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_2b.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbWMapDomain
import Theorems.hex_5e.hex_b9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_J_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {σ κ τ τ' K : Type} [Field K]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (F : MvPowerSeries σ K) (r : MvPolynomial τ K) (Q : MvPolynomial σ (MvPolynomial τ K)) :
    eb_J F (MvPolynomial.C r * Q) = r * eb_J F Q := by
  rw [eb_J_subset F (MvPolynomial.C r * Q) Q.support (by
    rw [MvPolynomial.C_mul']
    exact MvPolynomial.support_smul)]
  unfold eb_J
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [MvPolynomial.coeff_C_mul, mul_smul_comm]
end Formalism.MainNotions.FormalGroupSystem.Pf
