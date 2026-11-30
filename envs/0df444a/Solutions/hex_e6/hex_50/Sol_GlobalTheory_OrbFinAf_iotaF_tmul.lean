-- Prove2me | solution 1 for GlobalTheory.OrbFinAf.iotaF_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:09:08.840137+00:00
-- url     : https://prove2.me/submissions/01aed5d7-c45d-4065-b818-7759abd8cd12

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.OrbFinAf
theorem _root_.solution (G : HTGroup p) (v : AwayP p) (a : Qv v) (x : G.F) :
    iotaF G v (a ⊗ₜ[ℚ] x) = a ⊗ₜ[ℚ] algebraMap G.F G.C x := rfl
end GlobalTheory.OrbFinAf
