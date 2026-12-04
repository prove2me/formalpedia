-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.dual_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:13:23.330202+00:00
-- url     : https://prove2.me/submissions/aec0d4d8-66c9-4d0d-8775-e2df7a2c7c3d

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_ac.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuCore
import Theorems.hex_d9.hex_34.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_smul_left
import Theorems.hex_4a.hex_97.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_sigA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution (i : Fin D.R.k) (w : VA X.B.I) (hw : w = sigA X.B.I X.ew • w) :
    hA X.B.I (X.bwd i) w = 0 := by
  have h1 : hA X.B.I (sigA X.B.I X.ew • X.bwd i) w = X.ew * hA X.B.I (X.bwd i) w := by
    rw [unitaryCongruence.hA_smul_left, unitaryCongruence.sigA_sigA]
  rw [← X.bwd_w i] at h1
  have h2 : hA X.B.I (X.bwd i) w = sigA X.B.I X.ew * hA X.B.I (X.bwd i) w := by
    conv_lhs => rw [hw]
    rw [unitaryCongruence.hA_smul_right]
  calc hA X.B.I (X.bwd i) w = X.ew * (sigA X.B.I X.ew * hA X.B.I (X.bwd i) w) := by rw [← h2, ← h1]
    _ = (X.ew * sigA X.B.I X.ew) * hA X.B.I (X.bwd i) w := by ring
    _ = 0 := by rw [X.ew_orth, zero_mul]
end Formalism.L2.SG.PoincareInHH.Cut.GU
