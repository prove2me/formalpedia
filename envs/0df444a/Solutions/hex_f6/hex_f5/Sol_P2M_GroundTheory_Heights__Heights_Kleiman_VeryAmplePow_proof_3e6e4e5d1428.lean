-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_proof_3e6e4e5d1428
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:59:40.090685+00:00
-- url     : https://prove2.me/submissions/c20942f8-5d12-4b1e-be16-5ca0f2e63e70

import Mathlib
import Definitions.hex_1e.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmplePowSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_d3.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow
import Theorems.hex_06.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_isVeryAmpleBy_mono_07d9c038b414

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise
noncomputable section
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace VeryAmplePow
theorem _root_.solution : VeryAmplePow.Statement.{u, w} := by
  intro S _ Ω _ _ N x H j hH hj
  obtain ⟨r, h, hv⟩ := hH
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hc : (r + 1) ^ (j + 1) - 1 + 1 = (r + 1) ^ (j + 1) :=
    Nat.sub_add_cancel (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero r)))
  exact ⟨_, _, VeryAmplePow.isVeryAmpleBy_mono hv (finFunctionFinEquiv.trans (finCongr hc.symm))⟩
end VeryAmplePow
end GroundTheory.Heights₂.Heights.Kleiman
