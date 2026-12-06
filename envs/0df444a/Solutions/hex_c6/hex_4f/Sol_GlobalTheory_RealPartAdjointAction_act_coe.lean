-- Prove2me | solution 1 for GlobalTheory.RealPartAdjointAction.act_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:35.314636+00:00
-- url     : https://prove2.me/submissions/0961c8ed-4f4d-49ed-96d1-a44af3659d9b

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_54.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReAddIm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RealPartAdjointAction
variable {r s : ℕ}
variable {W U I : Type} [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  (a : Mat r s →ₗ[ℂ] Module.End ℂ W) (b : Mat r s → Module.End ℂ U) (j : I → W →ₗ[ℂ] U)
variable {a b j}
namespace GlobalTheory.RealPartAdjointAction
theorem _root_.solution (h : Eqv a b j) (Z : Mat r s) (y : Sp j) : (act h Z y : U) = cx b Z y := rfl
end GlobalTheory.RealPartAdjointAction
